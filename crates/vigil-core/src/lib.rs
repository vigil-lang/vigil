//! Vigil Core, the subset of Vigil compiled without LLVM.

pub mod export;
pub mod generate;
pub mod print;
pub mod types;

use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Bits {
    B8,
    B16,
    B32,
    B64,
}

impl Bits {
    pub fn count(self) -> u32 {
        match self {
            Bits::B8 => 8,
            Bits::B16 => 16,
            Bits::B32 => 32,
            Bits::B64 => 64,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct IntTy {
    pub signed: bool,
    pub bits: Bits,
}

impl IntTy {
    pub const U8: IntTy = IntTy {
        signed: false,
        bits: Bits::B8,
    };
    pub const U32: IntTy = IntTy {
        signed: false,
        bits: Bits::B32,
    };

    pub fn name(self) -> String {
        format!(
            "{}{}",
            if self.signed { "i" } else { "u" },
            self.bits.count()
        )
    }

    pub fn min(self) -> i128 {
        if self.signed {
            -(1i128 << (self.bits.count() - 1))
        } else {
            0
        }
    }

    pub fn max(self) -> i128 {
        if self.signed {
            (1i128 << (self.bits.count() - 1)) - 1
        } else {
            (1i128 << self.bits.count()) - 1
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Ty {
    Int { t: IntTy },
    Bool,
    Array { elem: IntTy, len: u64 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum UnOp {
    Neg,
    Bitnot,
    Not,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Band,
    Bor,
    Bxor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

impl BinOp {
    pub fn is_comparison(self) -> bool {
        matches!(
            self,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
        )
    }

    pub fn is_logical(self) -> bool {
        matches!(self, BinOp::And | BinOp::Or)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Expr {
    Lit {
        t: IntTy,
        value: i128,
    },
    Bool {
        value: bool,
    },
    Var {
        x: usize,
    },
    Index {
        array: usize,
        i: Box<Expr>,
    },

    Packet {
        offset: Box<Expr>,
    },

    Len,
    Un {
        op: UnOp,
        t: IntTy,
        e: Box<Expr>,
    },
    Bin {
        op: BinOp,
        t: IntTy,
        a: Box<Expr>,
        b: Box<Expr>,
    },
    Cast {
        t: IntTy,
        e: Box<Expr>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Action {
    Aborted,
    Drop,
    Pass,
    Tx,
    Redirect,
}

impl Action {
    pub const ALL: [Action; 5] = [
        Action::Aborted,
        Action::Drop,
        Action::Pass,
        Action::Tx,
        Action::Redirect,
    ];

    pub fn value(self) -> u32 {
        Action::ALL.iter().position(|&a| a == self).unwrap() as u32
    }

    pub fn variant(self) -> &'static str {
        ["ABORTED", "DROP", "PASS", "TX", "REDIRECT"][self.value() as usize]
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Stmt {
    Skip,
    Assign {
        x: usize,
        e: Expr,
    },
    Store {
        array: usize,
        i: Expr,
        e: Expr,
    },
    PacketStore {
        offset: Expr,
        e: Expr,
    },
    Seq {
        a: Box<Stmt>,
        b: Box<Stmt>,
    },
    Ite {
        cond: Expr,
        thn: Box<Stmt>,
        els: Box<Stmt>,
    },

    Loop {
        x: usize,
        t: IntTy,
        count: u64,
        body: Box<Stmt>,
    },
    Ret {
        action: Action,
    },
}

impl Stmt {
    pub fn seq(stmts: Vec<Stmt>) -> Stmt {
        stmts
            .into_iter()
            .rev()
            .reduce(|b, a| Stmt::Seq {
                a: Box::new(a),
                b: Box::new(b),
            })
            .unwrap_or(Stmt::Skip)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Program {
    pub locals: Vec<Ty>,
    pub body: Stmt,
}

pub fn normalize(p: &Program) -> Program {
    fn stmt(s: &Stmt) -> Stmt {
        let mut out = Vec::new();
        collect(s, &mut out);
        Stmt::seq(out)
    }
    fn collect(s: &Stmt, out: &mut Vec<Stmt>) {
        match s {
            Stmt::Seq { a, b } => {
                collect(a, out);
                collect(b, out);
            }
            Stmt::Skip => {}
            Stmt::Ite { cond, thn, els } => out.push(Stmt::Ite {
                cond: cond.clone(),
                thn: Box::new(stmt(thn)),
                els: Box::new(stmt(els)),
            }),
            Stmt::Loop { x, t, count, body } => out.push(Stmt::Loop {
                x: *x,
                t: *t,
                count: *count,
                body: Box::new(stmt(body)),
            }),
            other => out.push(other.clone()),
        }
    }
    Program {
        locals: p.locals.clone(),
        body: stmt(&p.body),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn serializes_like_lean() {
        let u8 = IntTy::U8;
        let p = Program {
            locals: vec![Ty::Int { t: u8 }, Ty::Bool],
            body: Stmt::seq(vec![
                Stmt::Assign {
                    x: 0,
                    e: Expr::Lit { t: u8, value: 3 },
                },
                Stmt::Ret {
                    action: Action::Drop,
                },
            ]),
        };
        let json = serde_json::to_string(&p).unwrap();
        assert_eq!(
            json,
            r#"{"locals":[{"int":{"t":{"signed":false,"bits":"b8"}}},"bool"],"body":{"seq":{"a":{"assign":{"x":0,"e":{"lit":{"t":{"signed":false,"bits":"b8"},"value":3}}}},"b":{"ret":{"action":"drop"}}}}}"#
        );
        assert_eq!(serde_json::from_str::<Program>(&json).unwrap(), p);
    }
}
