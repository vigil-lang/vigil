//! Descriptions of the memory layout of types, exported for userspace.

use vigil_sema::maps::MapKind;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeDesc {
    Int {
        bytes: u32,
        signed: bool,

        big_endian: bool,
    },

    Bool,

    Fixed {
        int_bits: u32,
        frac_bits: u32,
    },
    Struct {
        name: String,

        fields: Vec<(String, u64, TypeDesc)>,
    },

    Enum {
        name: String,

        variants: Vec<(String, Vec<(u64, TypeDesc)>)>,
    },

    Option {
        inner: Box<TypeDesc>,
        offset: u64,
    },

    Array {
        element: Box<TypeDesc>,
        len: u64,
        stride: u64,
    },

    Unit,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MapDesc {
    pub name: String,
    pub kind: MapKind,
    pub key: TypeDesc,
    pub value: TypeDesc,

    pub key_size: u64,

    pub value_size: u64,
    pub max_entries: u32,
}

fn read(bytes: &[u8], offset: u64, len: u32) -> Option<&[u8]> {
    let start = usize::try_from(offset).ok()?;
    bytes.get(start..start + len as usize)
}

impl TypeDesc {
    pub fn decode(&self, bytes: &[u8]) -> String {
        self.decode_at(bytes, 0)
    }

    fn decode_at(&self, bytes: &[u8], at: u64) -> String {
        match self {
            TypeDesc::Int {
                bytes: size,
                signed,
                big_endian,
            } => {
                let Some(raw) = read(bytes, at, *size) else {
                    return "?".into();
                };
                let mut buffer = [0u8; 8];
                buffer[..raw.len()].copy_from_slice(raw);
                if *big_endian {
                    buffer[..raw.len()].reverse();
                }
                let value = u64::from_le_bytes(buffer);
                if *signed {
                    let shift = 64 - 8 * size;
                    (((value << shift) as i64) >> shift).to_string()
                } else {
                    value.to_string()
                }
            }
            TypeDesc::Bool => match read(bytes, at, 1) {
                Some([0]) => "False".into(),
                Some(_) => "True".into(),
                None => "?".into(),
            },
            TypeDesc::Fixed { frac_bits, .. } => match read(bytes, at, 4) {
                Some(raw) => {
                    let raw = i32::from_le_bytes(raw.try_into().unwrap());
                    let value = f64::from(raw) / f64::from(1u32 << frac_bits);

                    let digits =
                        (f64::from(*frac_bits) * std::f64::consts::LOG10_2).ceil() as usize;
                    let text = format!("{value:.digits$}");
                    let text = text.trim_end_matches('0').trim_end_matches('.');
                    if text.contains('.') {
                        text.to_string()
                    } else {
                        format!("{text}.0")
                    }
                }
                None => "?".into(),
            },
            TypeDesc::Struct { name, fields } => {
                let fields: Vec<_> = fields
                    .iter()
                    .map(|(field, offset, ty)| {
                        format!("{field}={}", ty.decode_at(bytes, at + offset))
                    })
                    .collect();
                format!("{name}({})", fields.join(", "))
            }
            TypeDesc::Enum { name, variants } => {
                let tag = read(bytes, at, 4).map(|b| u32::from_le_bytes(b.try_into().unwrap()));
                match tag.and_then(|t| variants.get(t as usize)) {
                    Some((variant, fields)) if fields.is_empty() => format!("{name}.{variant}"),
                    Some((variant, fields)) => {
                        let fields: Vec<_> = fields
                            .iter()
                            .map(|(offset, ty)| ty.decode_at(bytes, at + offset))
                            .collect();
                        format!("{name}.{variant}({})", fields.join(", "))
                    }
                    None => format!("{name}.?"),
                }
            }
            TypeDesc::Option { inner, offset } => match read(bytes, at, 1) {
                Some([0]) => "None".into(),
                Some(_) => format!("Some({})", inner.decode_at(bytes, at + offset)),
                None => "?".into(),
            },
            TypeDesc::Array {
                element,
                len,
                stride,
            } => {
                if matches!(
                    **element,
                    TypeDesc::Int {
                        bytes: 1,
                        signed: false,
                        ..
                    }
                ) && let Some(raw) = read(bytes, at, *len as u32)
                {
                    let text: &[u8] = raw.split(|&b| b == 0).next().unwrap_or(raw);
                    let tail_is_zero = raw[text.len()..].iter().all(|&b| b == 0);
                    if !text.is_empty()
                        && tail_is_zero
                        && text.iter().all(|b| b.is_ascii_graphic() || *b == b' ')
                    {
                        return format!("{:?}", String::from_utf8_lossy(text));
                    }
                }
                let elements: Vec<_> = (0..*len)
                    .map(|i| element.decode_at(bytes, at + i * stride))
                    .collect();
                format!("[{}]", elements.join(", "))
            }
            TypeDesc::Unit => "()".into(),
        }
    }
}

#[derive(Debug, Default)]
pub struct Encoding {
    pub bytes: Vec<u8>,

    pub quantized: usize,

    pub saturated: usize,

    pub max_error: f64,
}

impl TypeDesc {
    pub fn encode(&self, json: &serde_json::Value, size: u64) -> Result<Encoding, String> {
        let mut out = Encoding {
            bytes: vec![0; size as usize],
            ..Default::default()
        };
        self.encode_at(json, 0, &mut out, "value")?;
        Ok(out)
    }

    fn encode_at(
        &self,
        json: &serde_json::Value,
        at: u64,
        out: &mut Encoding,
        path: &str,
    ) -> Result<(), String> {
        use serde_json::Value;
        let write = |out: &mut Encoding, bytes: &[u8]| -> Result<(), String> {
            let start = at as usize;
            let slot = out
                .bytes
                .get_mut(start..start + bytes.len())
                .ok_or_else(|| format!("{path}: beyond the value"))?;
            slot.copy_from_slice(bytes);
            Ok(())
        };
        match self {
            TypeDesc::Int {
                bytes,
                signed,
                big_endian,
            } => {
                let value = match json {
                    Value::Number(n) => n
                        .as_i64()
                        .map(i128::from)
                        .or_else(|| n.as_u64().map(i128::from)),
                    Value::Bool(b) => Some(i128::from(*b)),
                    _ => None,
                }
                .ok_or_else(|| format!("{path}: expected an integer, found {json}"))?;
                let bits = 8 * *bytes;
                let (min, max) = if *signed {
                    (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
                } else {
                    (0, (1i128 << bits) - 1)
                };
                if value < min || value > max {
                    return Err(format!("{path}: {value} does not fit in {bits} bits"));
                }
                let mut le = (value as u64).to_le_bytes()[..*bytes as usize].to_vec();
                if *big_endian {
                    le.reverse();
                }
                write(out, &le)
            }
            TypeDesc::Bool => match json {
                Value::Bool(b) => write(out, &[u8::from(*b)]),
                _ => Err(format!("{path}: expected a boolean, found {json}")),
            },
            TypeDesc::Fixed {
                int_bits,
                frac_bits,
            } => {
                let value = json
                    .as_f64()
                    .ok_or_else(|| format!("{path}: expected a number, found {json}"))?;
                let scaled = (value * f64::from(1u32 << frac_bits)).round();
                let hi = ((1i64 << (int_bits + frac_bits - 1)) - 1) as f64;
                let lo = -hi - 1.0;
                let raw = scaled.clamp(lo, hi);
                out.quantized += 1;
                if raw != scaled {
                    out.saturated += 1;
                }
                let stored = raw / f64::from(1u32 << frac_bits);
                out.max_error = out.max_error.max((value - stored).abs());
                write(out, &(raw as i32).to_le_bytes())
            }
            TypeDesc::Struct { fields, .. } => match json {
                Value::Object(map) => {
                    for (name, offset, ty) in fields {
                        let value = map
                            .get(name)
                            .ok_or_else(|| format!("{path}: missing field `{name}`"))?;
                        ty.encode_at(value, at + offset, out, &format!("{path}.{name}"))?;
                    }
                    if let Some(extra) = map.keys().find(|k| !fields.iter().any(|f| &f.0 == *k)) {
                        return Err(format!("{path}: no field `{extra}`"));
                    }
                    Ok(())
                }

                _ if fields.len() == 1 => {
                    let (name, offset, ty) = &fields[0];
                    ty.encode_at(json, at + offset, out, &format!("{path}.{name}"))
                }
                _ => Err(format!("{path}: expected an object, found {json}")),
            },
            TypeDesc::Enum { variants, .. } => {
                let (name, values) = match json {
                    Value::String(name) => (name.as_str(), &[][..]),
                    Value::Object(map) if map.len() == 1 => {
                        let (name, values) = map.iter().next().unwrap();
                        match values {
                            Value::Array(values) => (name.as_str(), values.as_slice()),
                            _ => (name.as_str(), std::slice::from_ref(values)),
                        }
                    }
                    _ => return Err(format!("{path}: expected a variant, found {json}")),
                };
                let (tag, (_, fields)) = variants
                    .iter()
                    .enumerate()
                    .find(|(_, (v, _))| v == name)
                    .ok_or_else(|| format!("{path}: no variant `{name}`"))?;
                if fields.len() != values.len() {
                    return Err(format!(
                        "{path}: `{name}` has {}, given {}",
                        vigil_diagnostics::plural(fields.len(), "field"),
                        values.len()
                    ));
                }
                write(out, &(tag as u32).to_le_bytes())?;
                for (i, ((offset, ty), value)) in fields.iter().zip(values).enumerate() {
                    ty.encode_at(value, at + offset, out, &format!("{path}.{name}.{i}"))?;
                }
                Ok(())
            }
            TypeDesc::Option { inner, offset } => {
                if json.is_null() {
                    return write(out, &[0]);
                }
                write(out, &[1])?;
                inner.encode_at(json, at + offset, out, path)
            }
            TypeDesc::Array {
                element,
                len,
                stride,
            } => {
                let Value::Array(items) = json else {
                    return Err(format!("{path}: expected an array, found {json}"));
                };
                if items.len() as u64 != *len {
                    return Err(format!(
                        "{path}: expected {}, found {}",
                        vigil_diagnostics::plural(*len, "element"),
                        items.len()
                    ));
                }
                for (i, item) in items.iter().enumerate() {
                    element.encode_at(
                        item,
                        at + i as u64 * stride,
                        out,
                        &format!("{path}[{i}]"),
                    )?;
                }
                Ok(())
            }
            TypeDesc::Unit => Ok(()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decodes_structs_arrays_and_text() {
        let desc = TypeDesc::Struct {
            name: "Event".into(),
            fields: vec![
                (
                    "pid".into(),
                    0,
                    TypeDesc::Int {
                        bytes: 4,
                        signed: false,
                        big_endian: false,
                    },
                ),
                (
                    "delta".into(),
                    4,
                    TypeDesc::Int {
                        bytes: 4,
                        signed: true,
                        big_endian: false,
                    },
                ),
                (
                    "comm".into(),
                    8,
                    TypeDesc::Array {
                        element: Box::new(TypeDesc::Int {
                            bytes: 1,
                            signed: false,
                            big_endian: false,
                        }),
                        len: 8,
                        stride: 1,
                    },
                ),
            ],
        };
        let mut bytes = Vec::new();
        bytes.extend(42u32.to_le_bytes());
        bytes.extend((-3i32).to_le_bytes());
        bytes.extend(b"bash\0\0\0\0");
        assert_eq!(
            desc.decode(&bytes),
            "Event(pid=42, delta=-3, comm=\"bash\")"
        );
    }

    #[test]
    fn decodes_options_and_enums() {
        let option = TypeDesc::Option {
            inner: Box::new(TypeDesc::Int {
                bytes: 2,
                signed: false,
                big_endian: false,
            }),
            offset: 2,
        };
        assert_eq!(option.decode(&[1, 0, 7, 0]), "Some(7)");
        assert_eq!(option.decode(&[0, 0, 7, 0]), "None");
        let shape = TypeDesc::Enum {
            name: "Shape".into(),
            variants: vec![
                ("Empty".into(), vec![]),
                (
                    "Circle".into(),
                    vec![(
                        8,
                        TypeDesc::Int {
                            bytes: 4,
                            signed: false,
                            big_endian: false,
                        },
                    )],
                ),
            ],
        };
        let mut bytes = vec![1, 0, 0, 0, 0, 0, 0, 0];
        bytes.extend(5u32.to_le_bytes());
        assert_eq!(shape.decode(&bytes), "Shape.Circle(5)");
    }

    #[test]
    fn encodes_models_from_json() {
        let q8_8 = TypeDesc::Fixed {
            int_bits: 8,
            frac_bits: 8,
        };

        let vector = TypeDesc::Struct {
            name: "Vector".into(),
            fields: vec![(
                "items".into(),
                0,
                TypeDesc::Array {
                    element: Box::new(q8_8.clone()),
                    len: 3,
                    stride: 4,
                },
            )],
        };
        let desc = TypeDesc::Struct {
            name: "Layer".into(),
            fields: vec![
                ("weights".into(), 0, vector.clone()),
                ("bias".into(), 12, q8_8.clone()),
                (
                    "label".into(),
                    16,
                    TypeDesc::Int {
                        bytes: 2,
                        signed: false,
                        big_endian: false,
                    },
                ),
            ],
        };
        let json = serde_json::json!({"weights": [0.5, -1.25, 200.0], "bias": 0.003, "label": 7});
        let encoded = desc.encode(&json, 20).unwrap();
        let raw = |i: usize| i32::from_le_bytes(encoded.bytes[i..i + 4].try_into().unwrap());
        assert_eq!((raw(0), raw(4), raw(8), raw(12)), (128, -320, 32767, 1));
        assert_eq!(&encoded.bytes[16..18], &[7, 0]);

        assert_eq!(encoded.saturated, 1);
        assert!(encoded.max_error > 72.0);
        assert_eq!(
            desc.decode(&encoded.bytes),
            "Layer(weights=Vector(items=[0.5, -1.25, 127.996]), bias=0.004, label=7)"
        );

        let short = serde_json::json!({"weights": [0.5], "bias": 0, "label": 1});
        assert_eq!(
            desc.encode(&short, 20).unwrap_err(),
            "value.weights.items: expected 3 elements, found 1"
        );
        let wide = serde_json::json!({"weights": [0, 0, 0], "bias": 0, "label": 70000});
        assert_eq!(
            desc.encode(&wide, 20).unwrap_err(),
            "value.label: 70000 does not fit in 16 bits"
        );
    }
}
