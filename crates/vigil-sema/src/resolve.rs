//! The module tree, the scope of each module, and name lookup.

use std::collections::HashMap;
use std::sync::{Arc, Mutex};

use vigil_btf::Btf;

use la_arena::{Arena, ArenaMap, Idx};
use vigil_diagnostics::{Diagnostic, Diagnostics, Span, codes};

use crate::hir::*;
use crate::ty::IntTy;

pub type NsId = Idx<Namespace>;

#[derive(Debug, Default)]
pub struct Namespace {
    pub children: HashMap<String, NsId>,

    pub module: Option<ModuleId>,

    pub kernel: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Def {
    Namespace(NsId),

    Item(Item),

    Builtin(Builtin),

    Kernel(u32),

    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Builtin {
    Int(IntTy),
    Bool,
    Str,

    Bytes,
    Option,
    Some,
    Print,
    Range,
    Min,
    Max,

    Clamp,

    SaturatingAdd,
    SaturatingSub,

    KPtr,

    F64,

    Stage,
    Math(Math),

    IsSome,
    IsNone,
    Value,

    Old,

    Run,

    SetTime,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Math {
    Exp,
    Log,
    Sqrt,
    Tanh,
    Floor,
    Round,
}

impl Builtin {
    fn by_name(name: &str) -> Option<Builtin> {
        if let Some(int) = IntTy::ALL.into_iter().find(|i| i.name() == name) {
            return Some(Builtin::Int(int));
        }
        Some(match name {
            "bool" => Builtin::Bool,
            "str" => Builtin::Str,
            "bytes" => Builtin::Bytes,
            "Option" => Builtin::Option,
            "Some" => Builtin::Some,
            "print" => Builtin::Print,
            "range" => Builtin::Range,
            "min" => Builtin::Min,
            "max" => Builtin::Max,
            "clamp" => Builtin::Clamp,
            "saturating_add" => Builtin::SaturatingAdd,
            "saturating_sub" => Builtin::SaturatingSub,
            "kptr" => Builtin::KPtr,
            "f64" => Builtin::F64,
            "stage" => Builtin::Stage,
            "is_some" => Builtin::IsSome,
            "is_none" => Builtin::IsNone,
            "value" => Builtin::Value,
            "old" => Builtin::Old,
            "run" => Builtin::Run,
            "set_time" => Builtin::SetTime,
            "exp" => Builtin::Math(Math::Exp),
            "log" => Builtin::Math(Math::Log),
            "sqrt" => Builtin::Math(Math::Sqrt),
            "tanh" => Builtin::Math(Math::Tanh),
            "floor" => Builtin::Math(Math::Floor),
            "round" => Builtin::Math(Math::Round),
            _ => return None,
        })
    }
}

#[derive(Debug)]
pub struct Scopes {
    pub namespaces: Arena<Namespace>,

    pub root: NsId,

    pub btf: Option<Arc<Btf>>,

    pub modules: ArenaMap<ModuleId, HashMap<String, (Def, Span)>>,

    private_uses: Mutex<Vec<Diagnostic>>,
}

impl Scopes {
    pub fn build(package: &Package, btf: Option<Arc<Btf>>, diags: &mut Diagnostics) -> Scopes {
        let mut namespaces = Arena::new();
        let root = namespaces.alloc(Namespace::default());
        let mut scopes = Scopes {
            namespaces,
            root,
            btf,
            modules: ArenaMap::default(),
            private_uses: Mutex::default(),
        };
        for (id, module) in package.modules.iter() {
            let ns = scopes.namespace_path(&module.path);
            scopes.namespaces[ns].module = Some(id);
        }

        if !scopes.namespaces[root].children.contains_key("kernel") {
            let kernel = scopes.namespaces.alloc(Namespace {
                kernel: true,
                ..Namespace::default()
            });
            scopes.namespaces[root]
                .children
                .insert("kernel".into(), kernel);
        }
        for (id, module) in package.modules.iter() {
            let scope = scopes.module_scope(package, id, module, diags);
            scopes.modules.insert(id, scope);
        }
        scopes
    }

    fn namespace_path(&mut self, path: &[String]) -> NsId {
        let mut ns = self.root;
        for segment in path {
            ns = match self.namespaces[ns].children.get(segment) {
                Some(&child) => child,
                None => {
                    let child = self.namespaces.alloc(Namespace::default());
                    self.namespaces[ns].children.insert(segment.clone(), child);
                    child
                }
            };
        }
        ns
    }

    fn module_scope(
        &self,
        package: &Package,
        id: ModuleId,
        module: &ModuleData,
        diags: &mut Diagnostics,
    ) -> HashMap<String, (Def, Span)> {
        let mut scope: HashMap<String, (Def, Span)> = HashMap::new();
        let mut define = |name: &Ident, def: Def, diags: &mut Diagnostics| {
            if name.text.is_empty() {
                return;
            }
            if let Some(&(_, kept)) = scope.get(&name.text) {
                let (first, again) = if name.span.start < kept.start {
                    (name.span, kept)
                } else {
                    (kept, name.span)
                };
                diags.push(
                    Diagnostic::error(format!("`{}` is defined twice", name.text))
                        .with_code(codes::DUPLICATE_DEFINITION)
                        .with_primary(again, "redefined here")
                        .with_secondary(first, "first defined here"),
                );
                return;
            }
            scope.insert(name.text.clone(), (def, name.span));
        };

        for &item in &module.items {
            define(item_name(package, item), Def::Item(item), diags);
        }
        for name in &module.unsupported {
            define(name, Def::Error, diags);
        }
        for import in &module.imports {
            match import {
                Import::From {
                    module: path,
                    names,
                } => {
                    let ns = self.resolve_module(path, diags);
                    for (name, alias) in names {
                        let def = match ns {
                            Some(ns) => self.import_member(package, id, ns, path, name, diags),
                            None => Def::Error,
                        };
                        define(alias.as_ref().unwrap_or(name), def, diags);
                    }
                }
                Import::Module { path, alias } => {
                    let def = self
                        .resolve_module(path, diags)
                        .map_or(Def::Error, Def::Namespace);
                    if let Some(name) = alias.as_ref().or(path.segments.last()) {
                        define(name, def, diags);
                    }
                }
            }
        }
        scope
    }

    fn resolve_module(&self, path: &PathRef, diags: &mut Diagnostics) -> Option<NsId> {
        let mut ns = self.root;
        for (i, segment) in path.segments.iter().enumerate() {
            match self.namespaces[ns].children.get(&segment.text) {
                Some(&child) => ns = child,
                None => {
                    let prefix: Vec<_> = path.segments[..=i]
                        .iter()
                        .map(|s| s.text.as_str())
                        .collect();
                    let mut diag =
                        Diagnostic::error(format!("unresolved module `{}`", prefix.join(".")))
                            .with_code(codes::UNRESOLVED_MODULE)
                            .with_primary(segment.span, "no such module");

                    if path.segments[0].text == "std" && i > 0 {
                        let mut names: Vec<_> = self.namespaces[ns]
                            .children
                            .keys()
                            .map(|name| format!("`{}.{name}`", prefix[..i].join(".")))
                            .collect();
                        names.sort();
                        let note = if names.is_empty() {
                            format!("`{}` has no modules", prefix[..i].join("."))
                        } else {
                            format!("`{}` has {}", prefix[..i].join("."), names.join(", "))
                        };
                        diag = diag.with_note(note);
                    }
                    diags.push(diag);
                    return None;
                }
            }
        }
        Some(ns)
    }

    fn import_member(
        &self,
        package: &Package,
        importer: ModuleId,
        ns: NsId,
        path: &PathRef,
        name: &Ident,
        diags: &mut Diagnostics,
    ) -> Def {
        if self.namespaces[ns].kernel {
            return self.kernel_member(name, diags);
        }
        match self.member(package, ns, &name.text) {
            Some(Def::Item(item)) => {
                let module = item_module(package, item);
                if name.text.starts_with('_') && module != importer {
                    diags.push(
                        Diagnostic::error(format!("`{}` is private", name.text))
                            .with_code(codes::PRIVATE_ITEM)
                            .with_primary(name.span, "private to its module")
                            .with_note("names starting with `_` cannot be imported"),
                    );
                    return Def::Error;
                }
                Def::Item(item)
            }
            Some(def) => def,
            None => {
                diags.push(
                    Diagnostic::error(format!("`{}` not found in module `{path}`", name.text))
                        .with_code(codes::UNRESOLVED_NAME)
                        .with_primary(name.span, "not found"),
                );
                Def::Error
            }
        }
    }

    fn kernel_member(&self, name: &Ident, diags: &mut Diagnostics) -> Def {
        let Some(btf) = &self.btf else {
            diags.push(
                Diagnostic::error("kernel types need the kernel's BTF")
                    .with_code(codes::UNRESOLVED_MODULE)
                    .with_primary(name.span, "cannot import kernel types")
                    .with_note(format!(
                        "Vigil reads `{}`, or the file named by `btf` in the `[target]` table of vigil.toml",
                        vigil_btf::VMLINUX
                    ))
                    .with_help(
                        "Linux kernels built with CONFIG_DEBUG_INFO_BTF have it; on macOS or Windows, or \
                         for another kernel, copy it from the target machine, extract it from the kernel's \
                         debug info (`pahole -J`) or take it from BTFHub, and name the file with `btf`",
                    ),
            );
            return Def::Error;
        };
        match btf.find_composite(&name.text) {
            Some(id) => Def::Kernel(id),
            None => {
                diags.push(
                    Diagnostic::error(format!(
                        "`{}` is not a struct or union of the kernel",
                        name.text
                    ))
                    .with_code(codes::UNRESOLVED_NAME)
                    .with_primary(name.span, "not found in the kernel's BTF"),
                );
                Def::Error
            }
        }
    }

    pub fn member(&self, package: &Package, ns: NsId, name: &str) -> Option<Def> {
        let namespace = &self.namespaces[ns];
        if namespace.kernel {
            return self
                .btf
                .as_ref()
                .and_then(|btf| btf.find_composite(name))
                .map(Def::Kernel);
        }
        if let Some(module) = namespace.module {
            let item = package.modules[module]
                .items
                .iter()
                .find(|&&item| item_name(package, item).text == name);
            if let Some(&item) = item {
                return Some(Def::Item(item));
            }
        }
        namespace
            .children
            .get(name)
            .map(|&child| Def::Namespace(child))
    }

    pub fn lookup(&self, module: ModuleId, name: &str) -> Option<Def> {
        if let Some((def, _)) = self.modules.get(module).and_then(|s| s.get(name)) {
            return Some(*def);
        }
        Builtin::by_name(name).map(Def::Builtin)
    }

    pub fn resolve_prefix(
        &self,
        package: &Package,
        module: ModuleId,
        segments: &[Ident],
    ) -> Option<(Def, usize)> {
        let first = segments.first()?;
        let mut def = self.lookup(module, &first.text)?;
        let mut used = 1;
        while let (Def::Namespace(ns), Some(next)) = (def, segments.get(used)) {
            match self.member(package, ns, &next.text) {
                Some(Def::Item(item))
                    if next.text.starts_with('_') && item_module(package, item) != module =>
                {
                    self.private_use(next);
                    def = Def::Error;
                    used += 1;
                }
                Some(member) => {
                    def = member;
                    used += 1;
                }
                None => break,
            }
        }
        Some((def, used))
    }
}

impl Scopes {
    fn private_use(&self, name: &Ident) {
        let mut uses = self.private_uses.lock().unwrap();
        if uses.iter().any(|d| d.anchor() == Some(name.span)) {
            return;
        }
        uses.push(
            Diagnostic::error(format!("`{}` is private", name.text))
                .with_code(codes::PRIVATE_ITEM)
                .with_primary(name.span, "private to its module")
                .with_note("names starting with `_` can only be used in their module"),
        );
    }

    pub fn take_private_uses(&self) -> Vec<Diagnostic> {
        std::mem::take(&mut *self.private_uses.lock().unwrap())
    }
}

pub fn item_name(package: &Package, item: Item) -> &Ident {
    match item {
        Item::Fn(id) => &package.fns[id].name,
        Item::Struct(id) => &package.structs[id].name,
        Item::Enum(id) => &package.enums[id].name,
        Item::Const(id) => &package.consts[id].name,
        Item::Alias(id) => &package.aliases[id].name,
        Item::Map(id) => &package.maps[id].name,
        Item::Protocol(id) => &package.protocols[id].name,
    }
}

fn item_module(package: &Package, item: Item) -> ModuleId {
    match item {
        Item::Fn(id) => package.fns[id].module,
        Item::Struct(id) => package.structs[id].module,
        Item::Enum(id) => package.enums[id].module,
        Item::Const(id) => package.consts[id].module,
        Item::Alias(id) => package.aliases[id].module,
        Item::Map(id) => package.maps[id].module,
        Item::Protocol(id) => package.protocols[id].module,
    }
}
