//! The HIR: a package after lowering, with names still unresolved.

use la_arena::{Arena, ArenaMap, Idx};
use vigil_diagnostics::{FileId, Span};

pub type ModuleId = Idx<ModuleData>;
pub type FnId = Idx<FnData>;
pub type StructId = Idx<StructData>;
pub type EnumId = Idx<EnumData>;
pub type ConstId = Idx<ConstData>;
pub type AliasId = Idx<AliasData>;
pub type MapId = Idx<MapData>;
pub type ProtocolId = Idx<ProtocolData>;

pub type ExprId = Idx<Expr>;
pub type StmtId = Idx<Stmt>;
pub type PatId = Idx<Pat>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ident {
    pub text: String,

    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PathRef {
    pub segments: Vec<Ident>,
    pub span: Span,
}

impl ModuleData {
    pub fn is_std(&self) -> bool {
        self.std
    }
}

impl std::fmt::Display for PathRef {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let segments: Vec<_> = self.segments.iter().map(|s| s.text.as_str()).collect();
        f.write_str(&segments.join("."))
    }
}

#[derive(Clone, Debug, Default)]
pub struct Package {
    pub modules: Arena<ModuleData>,
    pub fns: Arena<FnData>,
    pub structs: Arena<StructData>,
    pub enums: Arena<EnumData>,
    pub consts: Arena<ConstData>,
    pub aliases: Arena<AliasData>,
    pub maps: Arena<MapData>,
    pub protocols: Arena<ProtocolData>,
}

#[derive(Clone, Debug)]
pub struct ModuleData {
    pub path: Vec<String>,

    pub file: FileId,

    pub items: Vec<Item>,

    pub imports: Vec<Import>,

    pub unsupported: Vec<Ident>,

    pub std: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Item {
    Fn(FnId),
    Struct(StructId),
    Enum(EnumId),
    Const(ConstId),
    Alias(AliasId),
    Map(MapId),
    Protocol(ProtocolId),
}

#[derive(Clone, Debug)]
pub enum Import {
    From {
        module: PathRef,
        names: Vec<(Ident, Option<Ident>)>,
    },

    Module {
        path: PathRef,
        alias: Option<Ident>,
    },
}

#[derive(Clone, Debug)]
pub struct Decorator {
    pub name: PathRef,
    pub args: Vec<DecoratorArg>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct DecoratorArg {
    pub name: Option<Ident>,
    pub value: ConstExpr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Owner {
    Struct(StructId),
    Enum(EnumId),
}

#[derive(Clone, Debug)]
pub struct FnData {
    pub name: Ident,
    pub module: ModuleId,

    pub owner: Option<Owner>,
    pub decorators: Vec<Decorator>,

    pub is_comptime: bool,
    pub generic_params: Vec<GenericParam>,

    pub instance: Option<Instance>,
    pub params: Vec<Param>,
    pub ret: Option<TypeRef>,
    pub body: Body,
    pub spans: BodySpans,

    pub contracts: Vec<Contract>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContractKind {
    Requires,

    Ensures,
}

#[derive(Clone, Debug)]
pub struct Contract {
    pub kind: ContractKind,
    pub expr: ExprId,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct GenericParam {
    pub name: Ident,

    pub bound: Option<TypeRef>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum InstanceArg {
    Ty(crate::ty::TyKey),

    Const(i128),
}

#[derive(Clone, Debug)]
pub struct Instance {
    pub generic: Item,

    pub args: Vec<InstanceArg>,

    pub env: Vec<(String, InstanceArg)>,
}

#[derive(Clone, Debug)]
pub struct ProtocolData {
    pub name: Ident,
    pub module: ModuleId,

    pub generic_params: Vec<GenericParam>,
    pub methods: Vec<ProtocolMethod>,
}

#[derive(Clone, Debug)]
pub struct ProtocolMethod {
    pub name: Ident,

    pub arity: usize,

    pub params: Vec<Option<TypeRef>>,

    pub ret: Option<TypeRef>,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub name: Ident,

    pub ty: Option<TypeRef>,

    pub default: Option<ConstExpr>,
}

#[derive(Clone, Debug)]
pub struct StructData {
    pub name: Ident,
    pub module: ModuleId,
    pub decorators: Vec<Decorator>,
    pub generic_params: Vec<GenericParam>,

    pub instance: Option<Instance>,

    pub bases: Vec<PathRef>,

    pub base_args: Vec<Vec<TypeArgRef>>,
    pub fields: Vec<FieldData>,
    pub methods: Vec<FnId>,
}

#[derive(Clone, Debug)]
pub struct FieldData {
    pub name: Ident,
    pub ty: TypeRef,
}

#[derive(Clone, Debug)]
pub struct EnumData {
    pub name: Ident,
    pub module: ModuleId,
    pub generic_params: Vec<GenericParam>,

    pub instance: Option<Instance>,

    pub bases: Vec<PathRef>,

    pub base_args: Vec<Vec<TypeArgRef>>,
    pub variants: Vec<VariantData>,
    pub methods: Vec<FnId>,
}

#[derive(Clone, Debug)]
pub struct VariantData {
    pub name: Ident,

    pub fields: Option<Vec<TypeRef>>,
}

#[derive(Clone, Debug)]
pub struct ConstData {
    pub name: Ident,
    pub module: ModuleId,
    pub ty: Option<TypeRef>,
    pub value: ConstExpr,
}

#[derive(Clone, Debug)]
pub struct MapData {
    pub name: Ident,
    pub module: ModuleId,
    pub is_event: bool,

    pub kind: PathRef,

    pub args: Vec<TypeArgRef>,

    pub params: Vec<DecoratorArg>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct AliasData {
    pub name: Ident,
    pub module: ModuleId,

    pub generic_params: Vec<GenericParam>,
    pub ty: TypeRef,
}

#[derive(Clone, Debug)]
pub enum TypeRef {
    Path {
        path: PathRef,
        args: Vec<TypeArgRef>,
        span: Span,
    },

    Option(Box<TypeRef>, Span),

    Array(Box<TypeRef>, ConstExpr, Span),

    Missing,
}

impl TypeRef {
    pub fn span(&self) -> Option<Span> {
        match self {
            TypeRef::Path { span, .. } | TypeRef::Option(_, span) | TypeRef::Array(_, _, span) => {
                Some(*span)
            }
            TypeRef::Missing => None,
        }
    }
}

#[derive(Clone, Debug)]
pub enum TypeArgRef {
    Type(TypeRef),
    Const(ConstExpr),
}

pub fn subst_type(ty: &TypeRef, params: &[(String, TypeArgRef)]) -> TypeRef {
    let lookup = |path: &PathRef| match path.segments.as_slice() {
        [segment] => params
            .iter()
            .find(|(n, _)| *n == segment.text)
            .map(|(_, a)| a),
        _ => None,
    };
    match ty {
        TypeRef::Path { path, args, span } => {
            if args.is_empty()
                && let Some(TypeArgRef::Type(t)) = lookup(path)
            {
                return t.clone();
            }
            TypeRef::Path {
                path: path.clone(),
                args: args.iter().map(|a| subst_arg(a, params)).collect(),
                span: *span,
            }
        }
        TypeRef::Option(inner, span) => TypeRef::Option(Box::new(subst_type(inner, params)), *span),
        TypeRef::Array(inner, len, span) => TypeRef::Array(
            Box::new(subst_type(inner, params)),
            subst_const(len, params),
            *span,
        ),
        TypeRef::Missing => TypeRef::Missing,
    }
}

fn subst_arg(arg: &TypeArgRef, params: &[(String, TypeArgRef)]) -> TypeArgRef {
    match arg {
        TypeArgRef::Type(TypeRef::Path { path, args, .. }) if args.is_empty() => {
            match path.segments.as_slice() {
                [segment] => match params.iter().find(|(n, _)| *n == segment.text) {
                    Some((_, a)) => a.clone(),
                    None => arg.clone(),
                },
                _ => arg.clone(),
            }
        }
        TypeArgRef::Type(t) => TypeArgRef::Type(subst_type(t, params)),
        TypeArgRef::Const(c) => TypeArgRef::Const(subst_const(c, params)),
    }
}

fn subst_const(c: &ConstExpr, params: &[(String, TypeArgRef)]) -> ConstExpr {
    match c {
        ConstExpr::Path(path) => match path.segments.as_slice() {
            [segment] => match params.iter().find(|(n, _)| *n == segment.text) {
                Some((_, TypeArgRef::Const(v))) => v.clone(),
                Some((_, TypeArgRef::Type(TypeRef::Path { path, args, .. })))
                    if args.is_empty() =>
                {
                    ConstExpr::Path(path.clone())
                }
                _ => c.clone(),
            },
            _ => c.clone(),
        },
        ConstExpr::Unary(op, e, span) => {
            ConstExpr::Unary(*op, Box::new(subst_const(e, params)), *span)
        }
        ConstExpr::Binary(op, a, b, span) => ConstExpr::Binary(
            *op,
            Box::new(subst_const(a, params)),
            Box::new(subst_const(b, params)),
            *span,
        ),
        ConstExpr::Call(f, args, span) => ConstExpr::Call(
            f.clone(),
            args.iter().map(|a| subst_const(a, params)).collect(),
            *span,
        ),
        ConstExpr::Array(items, span) => ConstExpr::Array(
            items.iter().map(|a| subst_const(a, params)).collect(),
            *span,
        ),
        _ => c.clone(),
    }
}

#[derive(Clone, Debug)]
pub enum ConstExpr {
    Int(u128, Span),
    Bool(bool, Span),

    Str(String, Span),

    Path(PathRef),
    Unary(UnaryOp, Box<ConstExpr>, Span),
    Binary(BinaryOp, Box<ConstExpr>, Box<ConstExpr>, Span),

    Call(PathRef, Vec<ConstExpr>, Span),

    Array(Vec<ConstExpr>, Span),

    Invalid(Span),

    Missing,
}

impl ConstExpr {
    pub fn span(&self) -> Option<Span> {
        match self {
            ConstExpr::Int(_, s)
            | ConstExpr::Bool(_, s)
            | ConstExpr::Str(_, s)
            | ConstExpr::Unary(_, _, s)
            | ConstExpr::Binary(_, _, _, s)
            | ConstExpr::Call(_, _, s)
            | ConstExpr::Array(_, s)
            | ConstExpr::Invalid(s) => Some(*s),
            ConstExpr::Path(p) => Some(p.span),
            ConstExpr::Missing => None,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Body {
    pub exprs: Arena<Expr>,
    pub stmts: Arena<Stmt>,
    pub pats: Arena<Pat>,

    pub root: Block,
}

#[derive(Clone, Debug, Default)]
pub struct BodySpans {
    pub exprs: ArenaMap<ExprId, Span>,
    pub stmts: ArenaMap<StmtId, Span>,
    pub pats: ArenaMap<PatId, Span>,
}

pub type Block = Vec<StmtId>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Not,

    Neg,

    BitNot,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    BitOr,
    BitXor,
    BitAnd,
    Shl,
    Shr,
    Add,
    Sub,
    Mul,

    Div,

    FloorDiv,
    Rem,
}

impl BinaryOp {
    pub fn is_comparison(self) -> bool {
        use BinaryOp::*;
        matches!(self, Eq | Ne | Lt | Le | Gt | Ge)
    }

    pub fn symbol(self) -> &'static str {
        match self {
            BinaryOp::Or => "or",
            BinaryOp::And => "and",
            BinaryOp::Eq => "==",
            BinaryOp::Ne => "!=",
            BinaryOp::Lt => "<",
            BinaryOp::Le => "<=",
            BinaryOp::Gt => ">",
            BinaryOp::Ge => ">=",
            BinaryOp::BitOr => "|",
            BinaryOp::BitXor => "^",
            BinaryOp::BitAnd => "&",
            BinaryOp::Shl => "<<",
            BinaryOp::Shr => ">>",
            BinaryOp::Add => "+",
            BinaryOp::Sub => "-",
            BinaryOp::Mul => "*",
            BinaryOp::Div => "/",
            BinaryOp::FloorDiv => "//",
            BinaryOp::Rem => "%",
        }
    }
}

#[derive(Clone, Debug)]
pub enum Expr {
    Missing,
    Int(u128),
    Float(f64),
    Bool(bool),

    Str(String),

    FStr(Vec<FStrPart>),
    None,

    Ellipsis,

    Name(String),
    Field {
        base: ExprId,
        name: Ident,
    },
    Call {
        callee: ExprId,
        args: Vec<Arg>,
    },
    Index {
        base: ExprId,
        indices: Vec<ExprId>,
    },
    Unary {
        op: UnaryOp,
        operand: ExprId,
    },
    Binary {
        op: BinaryOp,
        lhs: ExprId,
        rhs: ExprId,
    },

    Try(ExprId),

    Array(Vec<ExprId>),
}

#[derive(Clone, Debug)]
pub enum FStrPart {
    Text(String),

    Expr(ExprId),
}

#[derive(Clone, Debug)]
pub struct Arg {
    pub name: Option<Ident>,
    pub value: ExprId,
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Expr(ExprId),

    Assign {
        target: ExprId,
        ty: Option<TypeRef>,
        value: Option<ExprId>,
    },

    AugAssign {
        target: ExprId,
        op: BinaryOp,
        value: ExprId,
    },
    Return(Option<ExprId>),
    If {
        cond: ExprId,
        then: Block,

        otherwise: Option<Block>,
    },
    For {
        decorators: Vec<Decorator>,

        invariants: Vec<ExprId>,
        binding: Ident,
        iter: ExprId,
        body: Block,
    },
    While {
        decorators: Vec<Decorator>,

        invariants: Vec<ExprId>,
        cond: ExprId,
        body: Block,
    },
    Match {
        scrutinee: ExprId,
        arms: Vec<MatchArm>,
    },
    Break,
    Continue,
    Pass,

    Comptime(Block),

    Missing,
}

#[derive(Clone, Debug)]
pub struct MatchArm {
    pub pat: PatId,
    pub guard: Option<ExprId>,
    pub body: Block,
}

#[derive(Clone, Debug)]
pub enum Pat {
    Missing,

    Wild,

    Bind(Ident),

    Int { value: u128, negative: bool },
    Bool(bool),

    Str,

    Float,
    None,

    Path(PathRef),

    TupleStruct { path: PathRef, fields: Vec<PatId> },

    Or(Vec<PatId>),
}
