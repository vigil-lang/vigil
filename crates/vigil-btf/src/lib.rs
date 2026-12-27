//! Reader of BTF, the BPF Type Format, for the kernel types imported with from
//! kernel import.

use std::collections::HashMap;
use std::fmt;
use std::path::Path;

pub const VMLINUX: &str = "/sys/kernel/btf/vmlinux";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Type {
    Void,
    Int {
        name: String,
        size: u32,
        signed: bool,
        boolean: bool,
    },
    Ptr(u32),
    Array {
        element: u32,
        len: u32,
    },
    Struct(Composite),
    Union(Composite),
    Enum {
        name: Option<String>,
        size: u32,
        signed: bool,
    },

    Fwd {
        name: String,
        union: bool,
    },
    Typedef {
        name: String,
        ty: u32,
    },

    Qualifier(u32),
    Float {
        size: u32,
    },

    Var {
        name: String,
        ty: u32,
    },

    Other,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Composite {
    pub name: Option<String>,

    pub size: u32,
    pub members: Vec<Member>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Member {
    pub name: Option<String>,
    pub ty: u32,

    pub bit_offset: u32,

    pub bitfield_size: u32,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Error(String);

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Error {}

#[derive(Debug)]
pub struct Btf {
    types: Vec<Type>,

    names: HashMap<String, u32>,
}

const KIND_INT: u32 = 1;
const KIND_PTR: u32 = 2;
const KIND_ARRAY: u32 = 3;
const KIND_STRUCT: u32 = 4;
const KIND_UNION: u32 = 5;
const KIND_ENUM: u32 = 6;
const KIND_FWD: u32 = 7;
const KIND_TYPEDEF: u32 = 8;
const KIND_VOLATILE: u32 = 9;
const KIND_CONST: u32 = 10;
const KIND_RESTRICT: u32 = 11;
const KIND_FUNC: u32 = 12;
const KIND_FUNC_PROTO: u32 = 13;
const KIND_VAR: u32 = 14;
const KIND_DATASEC: u32 = 15;
const KIND_FLOAT: u32 = 16;
const KIND_DECL_TAG: u32 = 17;
const KIND_TYPE_TAG: u32 = 18;
const KIND_ENUM64: u32 = 19;

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn u32(&mut self) -> Result<u32, Error> {
        let word = self
            .bytes
            .get(self.at..self.at + 4)
            .ok_or_else(|| Error("truncated BTF type section".into()))?;
        self.at += 4;
        Ok(u32::from_le_bytes(word.try_into().unwrap()))
    }

    fn skip(&mut self, words: usize) {
        self.at += 4 * words;
    }
}

impl Btf {
    pub fn from_file(path: impl AsRef<Path>) -> Result<Btf, Error> {
        let path = path.as_ref();
        let bytes = std::fs::read(path)
            .map_err(|e| Error(format!("could not read {}: {e}", path.display())))?;
        Btf::parse(&bytes)
    }

    pub fn parse(bytes: &[u8]) -> Result<Btf, Error> {
        let word = |at: usize| -> Result<u32, Error> {
            bytes
                .get(at..at + 4)
                .map(|w| u32::from_le_bytes(w.try_into().unwrap()))
                .ok_or_else(|| Error("truncated BTF header".into()))
        };
        if bytes.len() < 24 || u16::from_le_bytes([bytes[0], bytes[1]]) != 0xeb9f {
            return Err(Error("not BTF (bad magic number)".into()));
        }
        let header_len = word(4)? as usize;
        let (type_off, type_len) = (word(8)? as usize, word(12)? as usize);
        let (str_off, str_len) = (word(16)? as usize, word(20)? as usize);
        let section = |off: usize, len: usize| {
            bytes
                .get(header_len + off..header_len + off + len)
                .ok_or_else(|| Error("BTF section out of bounds".into()))
        };
        let strings = section(str_off, str_len)?;

        let string = |offset: u32| -> Option<String> {
            let start = offset as usize;
            if start == 0 || start >= strings.len() {
                return None;
            }
            let end = strings[start..].iter().position(|&b| b == 0)? + start;
            Some(String::from_utf8_lossy(&strings[start..end]).into_owned())
        };

        let mut reader = Reader {
            bytes: section(type_off, type_len)?,
            at: 0,
        };
        let mut types = vec![Type::Void];
        while reader.at < reader.bytes.len() {
            let name = string(reader.u32()?);
            let info = reader.u32()?;
            let size_or_type = reader.u32()?;
            let vlen = (info & 0xffff) as usize;
            let kind = (info >> 24) & 0x1f;
            let kind_flag = info >> 31 == 1;
            let ty = match kind {
                KIND_INT => {
                    let encoding = reader.u32()?;
                    Type::Int {
                        name: name.unwrap_or_default(),
                        size: size_or_type,
                        signed: (encoding >> 24) & 1 == 1,
                        boolean: (encoding >> 24) & 4 == 4,
                    }
                }
                KIND_PTR => Type::Ptr(size_or_type),
                KIND_ARRAY => {
                    let element = reader.u32()?;
                    let _index = reader.u32()?;
                    let len = reader.u32()?;
                    Type::Array { element, len }
                }

                KIND_STRUCT | KIND_UNION => {
                    let mut members = Vec::with_capacity(vlen);
                    for _ in 0..vlen {
                        let member_name = string(reader.u32()?);
                        let member_ty = reader.u32()?;
                        let offset = reader.u32()?;
                        let (bit_offset, bitfield_size) = if kind_flag {
                            (offset & 0x00ff_ffff, offset >> 24)
                        } else {
                            (offset, 0)
                        };
                        members.push(Member {
                            name: member_name,
                            ty: member_ty,
                            bit_offset,
                            bitfield_size,
                        });
                    }
                    let composite = Composite {
                        name,
                        size: size_or_type,
                        members,
                    };
                    if kind == KIND_STRUCT {
                        Type::Struct(composite)
                    } else {
                        Type::Union(composite)
                    }
                }
                KIND_ENUM => {
                    reader.skip(2 * vlen);
                    Type::Enum {
                        name,
                        size: size_or_type,
                        signed: kind_flag,
                    }
                }
                KIND_ENUM64 => {
                    reader.skip(3 * vlen);
                    Type::Enum {
                        name,
                        size: size_or_type,
                        signed: kind_flag,
                    }
                }
                KIND_FWD => Type::Fwd {
                    name: name.unwrap_or_default(),
                    union: kind_flag,
                },
                KIND_TYPEDEF => Type::Typedef {
                    name: name.unwrap_or_default(),
                    ty: size_or_type,
                },
                KIND_VOLATILE | KIND_CONST | KIND_RESTRICT | KIND_TYPE_TAG => {
                    Type::Qualifier(size_or_type)
                }
                KIND_FLOAT => Type::Float { size: size_or_type },
                KIND_FUNC => Type::Other,
                KIND_FUNC_PROTO => {
                    reader.skip(2 * vlen);
                    Type::Other
                }
                KIND_VAR => {
                    reader.skip(1);
                    Type::Var {
                        name: name.unwrap_or_default(),
                        ty: size_or_type,
                    }
                }
                KIND_DECL_TAG => {
                    reader.skip(1);
                    Type::Other
                }
                KIND_DATASEC => {
                    reader.skip(3 * vlen);
                    Type::Other
                }
                other => return Err(Error(format!("unknown BTF kind {other}"))),
            };
            types.push(ty);
        }

        let mut names = HashMap::new();
        for (id, ty) in types.iter().enumerate() {
            let name = match ty {
                Type::Struct(c) | Type::Union(c) => c.name.clone(),
                _ => None,
            };
            if let Some(name) = name {
                let complete = matches!(&types[id], Type::Struct(c) | Type::Union(c) if !c.members.is_empty() || c.size > 0);
                if complete || !names.contains_key(&name) {
                    names.insert(name, id as u32);
                }
            }
        }
        for (id, ty) in types.iter().enumerate() {
            if let Type::Typedef { name, .. } = ty {
                names.entry(name.clone()).or_insert(id as u32);
            }
        }
        Ok(Btf { types, names })
    }

    pub fn get(&self, id: u32) -> &Type {
        self.types.get(id as usize).unwrap_or(&Type::Void)
    }

    pub fn len(&self) -> usize {
        self.types.len()
    }

    pub fn is_empty(&self) -> bool {
        self.types.len() <= 1
    }

    pub fn resolve(&self, mut id: u32) -> u32 {
        for _ in 0..64 {
            match self.get(id) {
                Type::Typedef { ty, .. } | Type::Qualifier(ty) => id = *ty,
                _ => break,
            }
        }
        id
    }

    pub fn find_composite(&self, name: &str) -> Option<u32> {
        let id = self.resolve(*self.names.get(name)?);
        match self.get(id) {
            Type::Struct(_) | Type::Union(_) => Some(id),
            Type::Fwd { name, .. } => self.names.get(name).copied().filter(|&i| i != id),
            _ => None,
        }
    }

    pub fn composite(&self, id: u32) -> Option<(u32, &Composite)> {
        let id = self.resolve(id);
        match self.get(id) {
            Type::Struct(c) | Type::Union(c) => Some((id, c)),
            Type::Fwd { name, .. } => {
                let complete = self.find_composite(name)?;
                match self.get(complete) {
                    Type::Struct(c) | Type::Union(c) => Some((complete, c)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub fn is_union(&self, id: u32) -> bool {
        matches!(self.get(self.resolve(id)), Type::Union(_))
    }

    pub fn size(&self, id: u32) -> u32 {
        match self.get(self.resolve(id)) {
            Type::Int { size, .. } | Type::Enum { size, .. } | Type::Float { size } => *size,
            Type::Ptr(_) => 8,
            Type::Array { element, len } => self.size(*element) * len,
            Type::Struct(c) | Type::Union(c) => c.size,
            _ => 0,
        }
    }

    pub fn find_member(&self, composite: u32, name: &str) -> Option<(Vec<u32>, Member, u32)> {
        let (_, c) = self.composite(composite)?;
        for (i, member) in c.members.iter().enumerate() {
            match &member.name {
                Some(n) if n == name => {
                    return Some((vec![i as u32], member.clone(), member.bit_offset / 8));
                }
                None => {
                    if let Some((mut path, found, offset)) = self.find_member(member.ty, name) {
                        path.insert(0, i as u32);
                        return Some((path, found, offset + member.bit_offset / 8));
                    }
                }
                _ => {}
            }
        }
        None
    }

    pub fn name(&self, id: u32) -> String {
        match self.get(id) {
            Type::Void => "void".into(),
            Type::Int { name, .. }
            | Type::Typedef { name, .. }
            | Type::Fwd { name, .. }
            | Type::Var { name, .. } => name.clone(),
            Type::Ptr(t) => format!("{} *", self.name(*t)),
            Type::Array { element, len } => format!("{}[{len}]", self.name(*element)),
            Type::Struct(c) => format!("struct {}", c.name.as_deref().unwrap_or("<anonymous>")),
            Type::Union(c) => format!("union {}", c.name.as_deref().unwrap_or("<anonymous>")),
            Type::Enum { name, .. } => format!("enum {}", name.as_deref().unwrap_or("<anonymous>")),
            Type::Qualifier(t) => self.name(*t),
            Type::Float { .. } => "float".into(),
            Type::Other => "?".into(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> Vec<u8> {
        let mut strings = b"\0int\0s\0a\0next\0b\0s_t\0".to_vec();
        strings.push(0);

        let name = |s: &str| -> u32 {
            let bytes = s.as_bytes();
            strings
                .windows(bytes.len() + 2)
                .position(|w| w[0] == 0 && &w[1..=bytes.len()] == bytes && w[bytes.len() + 1] == 0)
                .unwrap() as u32
                + 1
        };
        let mut types: Vec<u32> = Vec::new();

        types.extend([name("int"), KIND_INT << 24, 4, (1 << 24) | 32]);

        types.extend([name("s"), (KIND_STRUCT << 24) | 3, 24]);
        types.extend([name("a"), 1, 0]);
        types.extend([name("next"), 3, 64]);
        types.extend([0, 4, 128]);

        types.extend([0, KIND_PTR << 24, 2]);

        types.extend([0, (KIND_UNION << 24) | 1, 4]);
        types.extend([name("b"), 1, 0]);

        types.extend([name("s_t"), KIND_TYPEDEF << 24, 2]);
        let type_bytes: Vec<u8> = types.iter().flat_map(|w| w.to_le_bytes()).collect();

        let mut blob = Vec::new();
        blob.extend(0xeb9fu16.to_le_bytes());
        blob.extend([1, 0]);
        blob.extend(24u32.to_le_bytes());
        blob.extend(0u32.to_le_bytes());
        blob.extend((type_bytes.len() as u32).to_le_bytes());
        blob.extend((type_bytes.len() as u32).to_le_bytes());
        blob.extend((strings.len() as u32).to_le_bytes());
        blob.extend(type_bytes);
        blob.extend(strings);
        blob
    }

    #[test]
    fn parses_structs_and_finds_members() {
        let btf = Btf::parse(&sample()).unwrap();
        let s = btf.find_composite("s").unwrap();
        assert_eq!(btf.find_composite("s_t"), Some(s));
        assert_eq!(btf.size(s), 24);
        let (path, member, offset) = btf.find_member(s, "next").unwrap();
        assert_eq!((path, offset), (vec![1], 8));
        assert_eq!(btf.name(member.ty), "struct s *");

        let (path, _, offset) = btf.find_member(s, "b").unwrap();
        assert_eq!((path, offset), (vec![2, 0], 16));
        assert!(btf.find_member(s, "missing").is_none());
    }

    #[test]
    fn rejects_other_files() {
        assert!(Btf::parse(b"\x7fELF and more bytes here....").is_err());
    }

    #[test]
    fn reads_the_running_kernel() {
        let Ok(btf) = Btf::from_file(VMLINUX) else {
            eprintln!("skipping: no {VMLINUX}");
            return;
        };
        let task = btf.find_composite("task_struct").expect("task_struct");
        for field in ["pid", "tgid", "real_parent", "comm"] {
            assert!(btf.find_member(task, field).is_some(), "{field}");
        }
        let (_, comm, _) = btf.find_member(task, "comm").unwrap();
        assert_eq!(btf.size(comm.ty), 16);
    }
}
