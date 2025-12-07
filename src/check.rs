use std::{collections::{BTreeMap, HashSet}, fmt::Display};

use crate::ast::{Expr, ExprEnv, Type, TypeEnv};
pub enum TypeError {
    Mismatch(Type, Type),
    UnknownVariable(String),
    ExpectedFunctionType(Type),
    ExpectedRecordType(Type),
    ExpectedUniversalType(Type),
    ExpectedExistentialType(Type),
    GuardNotBoolean(Type),
    ArmsTypeMismatch(Type, Type),
    RecordLabelNotFound(String),
    
}
impl Display for TypeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            TypeError::Mismatch(ty1, ty2) => write!(f, "Type mismatch. found: {}, expected: {}", ty1, ty2),
            TypeError::UnknownVariable(name) => write!(f, "Unknown variable: {}", name),
            TypeError::ExpectedFunctionType(ty) => write!(f, "Expected function type, found: {}", ty),
            TypeError::ExpectedRecordType(ty) => write!(f, "Expected record type, found: {}", ty),
            TypeError::ExpectedUniversalType(ty) => write!(f, "Expected universal type, found: {}", ty),
            TypeError::ExpectedExistentialType(ty) => write!(f, "Expected existential type, found: {}", ty),
            TypeError::GuardNotBoolean(ty) => write!(f, "Guard of conditional not a boolean, found: {}", ty),
            TypeError::ArmsTypeMismatch(ty1, ty2) => write!(f, "Arms of conditional have different types: {} vs {}", ty1, ty2),
            TypeError::RecordLabelNotFound(label) => write!(f, "Record label not found: {}", label),
        }
    }
    
}
pub fn simplify(ty: &Type, type_env: &TypeEnv) -> Type {
    match ty {
        Type::TyBool => Type::TyBool,
        Type::TyNat => Type::TyNat,
        Type::TyArrow(arg_ty, ret_ty) => {
            let arg_ty1 = simplify(arg_ty, type_env);
            let ret_ty1 = simplify(ret_ty, type_env);
            Type::TyArrow(Box::new(arg_ty1), Box::new(ret_ty1))
        }
        Type::TyRecord(fields) => {
            let mut fields1 = BTreeMap::new();
            for (k, v) in fields {
                fields1.insert(k.to_string(), simplify(v, type_env));
            }
            Type::TyRecord(fields1)
        }
        Type::TyVar(name) => match type_env.get(name) {
            Some(ty1) => ty1.clone(),
            None => Type::TyVar(name.clone()),
        },
        Type::TyAll(name, ty1) => Type::TyAll(name.clone(), Box::new(simplify(ty1, type_env))),
        Type::TySome(name, ty1) => Type::TySome(name.clone(), Box::new(simplify(ty1, type_env))),
    }
}

fn free_ty_vars(ty: &Type) -> HashSet<String> {
    match ty {
        Type::TyBool => HashSet::new(),
        Type::TyNat => HashSet::new(),
        Type::TyArrow(arg_ty, ret_ty) => {
            let mut vars = free_ty_vars(arg_ty);
            vars.extend(free_ty_vars(ret_ty));
            vars
        }
        Type::TyRecord(fields) => {
            let mut vars = HashSet::new();
            for (_, v) in fields {
                vars.extend(free_ty_vars(v));
            }
            vars
        }
        Type::TyVar(name) => {
            let mut vars = HashSet::new();
            vars.insert(name.to_string());
            vars
        }
        Type::TyAll(name, ty1) => {
            let mut vars = free_ty_vars(ty1);
            vars.insert(name.to_string());
            vars
        }
        Type::TySome(name, ty1) => {
            let mut vars = free_ty_vars(ty1);
            vars.insert(name.to_string());
            vars
        }
    }
}

fn substitute(from: String, to: &Type, ty: Type) -> Type {
    match ty {
        Type::TyBool => Type::TyBool,
        Type::TyNat => Type::TyNat,
        Type::TyArrow(arg_ty, ret_ty) => {
            let arg_ty1 = substitute(from.to_string(), to, *arg_ty);
            let ret_ty1 = substitute(from.to_string(), to, *ret_ty);
            Type::TyArrow(Box::new(arg_ty1), Box::new(ret_ty1))
        }
        Type::TyRecord(fields) => {
            let new_fields = fields
                .iter()
                .map(|(k, v)| {
                    (
                        k.to_string(),
                        substitute(from.to_string(), to, (*v).clone()),
                    )
                })
                .collect();
            Type::TyRecord(new_fields)
        }
        Type::TyVar(name) if name == from => (*to).clone(),
        Type::TyVar(name) => Type::TyVar(name),
        Type::TyAll(name, ty1) => {
            assert!(name != from && !free_ty_vars(to).contains(&name));
            Type::TyAll(name, Box::new(substitute(from, to, *ty1)))
        }
        Type::TySome(name, ty1) => {
            assert!(name != from && !free_ty_vars(to).contains(&name));
            Type::TySome(name, Box::new(substitute(from, to, *ty1)))
        }
    }
}

pub fn type_of(expr: &Expr, type_env: &mut TypeEnv, expr_env: &mut ExprEnv) -> Result<Type, TypeError> {
    match expr {
        Expr::Nat(_) => Ok(Type::TyNat),
        Expr::Bool(_) => Ok(Type::TyBool),
        Expr::If(pred, conseq, alt) => {
            let ty_pred = type_of(pred, type_env, expr_env)?;
            if ty_pred != Type::TyBool {
                return Err(TypeError::GuardNotBoolean(ty_pred));
            }
            let ty_conseq = type_of(conseq, type_env, expr_env)?;
            let ty_alt = type_of(alt, type_env, expr_env)?;
            if ty_conseq != ty_alt {
                return Err(TypeError::ArmsTypeMismatch(ty_conseq, ty_alt));
            }
            Ok(ty_conseq)
        }
        Expr::IsZero(expr1) => {
            let ty1 = type_of(expr1, type_env, expr_env)?;
            if ty1 != Type::TyNat {
                return Err(TypeError::Mismatch(ty1, Type::TyNat));
            }
            Ok(Type::TyBool)
        }
        Expr::Succ(expr1) => {
            let ty1 = type_of(expr1, type_env, expr_env)?;
            if ty1 != Type::TyNat {
                return Err(TypeError::Mismatch(ty1, Type::TyNat));
            }
            Ok(Type::TyNat)
        }
        Expr::Record(fields) => {
            let mut ty_fields = BTreeMap::new();
            for (k, v) in fields {
                ty_fields.insert(k.to_string(), type_of(v, type_env, expr_env)?);
            }
            Ok(Type::TyRecord(ty_fields))
        }
        Expr::Proj(expr1, name) => {
            let ty1 = type_of(expr1, type_env, expr_env)?;
            match ty1 {
                Type::TyRecord(ty_fields) => match ty_fields.get(name) {
                    Some(ty2) => Ok(ty2.clone()),
                    None => {
                        Err(TypeError::RecordLabelNotFound(name.to_string()))
                    }
                },
                _ => Err(TypeError::ExpectedRecordType(ty1)),
            }
        }
        Expr::Var(name) => match type_env.get(name) {
            Some(ty) => Ok(ty.clone()),
            None => match expr_env.get(name) {
                Some(e) => type_of(&(*e).clone(), type_env, expr_env),
                None => {
                    Err(TypeError::UnknownVariable(name.to_string()))
                }
            },
        },
        Expr::Abs(param, ty, body) => {
            let ty1 = simplify(ty, type_env);
            type_env.insert(param.to_string(), ty1.clone());
            let ty_body = type_of(body, type_env, expr_env)?;
            Ok(Type::TyArrow(Box::new(ty1), Box::new(ty_body)))
        }
        Expr::App(fun, arg) => {
            let ty_fun = type_of(fun, type_env, expr_env)?;
            match ty_fun {
                Type::TyArrow(arg_ty, ret_ty) => {
                    let arg_ty1 = type_of(arg, type_env, expr_env)?;
                    if arg_ty1 != *arg_ty {
                        return Err(TypeError::Mismatch(arg_ty1, *arg_ty));
                    }
                    Ok(*ret_ty)
                }
                _ => Err(TypeError::ExpectedFunctionType(ty_fun)),
            }
        }
        Expr::Let(binding, rhs, body) => {
            let ty_rhs = type_of(rhs, type_env, expr_env)?;
            type_env.insert(binding.to_string(), ty_rhs);
            type_of(body, type_env, expr_env)
        }
        Expr::Ascribe(expr1, ty) => {
            let ty1 = type_of(expr1, type_env, expr_env)?;
            let ty2 = simplify(ty, type_env);
            if ty1 != ty2 {
               return Err(TypeError::Mismatch(ty1, ty2)); 
            }
            Ok(ty2)
        }
        Expr::TyAbs(name, expr1) => {
            type_env.insert(name.to_string(), Type::TyVar(name.to_string()));
            let ty1 = type_of(expr1, type_env, expr_env)?;
            Ok(Type::TyAll(name.to_string(), Box::new(ty1)))
        }
        Expr::TyApp(expr1, ty) => {
            let ty1 = type_of(expr1, type_env, expr_env)?;
            match ty1 {
                Type::TyAll(name, body_ty) => Ok(substitute(name, ty, *body_ty)),
                _ => Err(TypeError::ExpectedUniversalType(ty1)),
            }
        }
        Expr::Pack(pack_ty, expr1, as_ty) => {
            let ty1 = type_of(expr1, type_env, expr_env)?;
            let as_ty_sim = simplify(as_ty, type_env);
            match &as_ty_sim {
                Type::TySome(name, ty2) => {
                    let ty3 = substitute(name.to_string(), pack_ty, (**ty2).clone());
                    if ty3 != ty1 {
                        return Err(TypeError::Mismatch(ty1, ty3));
                    }
                    Ok(as_ty_sim)
                }
                _ => Err(TypeError::ExpectedExistentialType(as_ty_sim)),
            }
        }
        Expr::Unpack(name_ty, name_expr, expr1, body) => {
            let mut type_env1 = type_env.clone();
            let ty1 = type_of(expr1, &mut type_env1, expr_env)?;
            match &ty1 {
                Type::TySome(name, ty2) => {
                    type_env.insert(name_expr.to_string(), (**ty2).clone());
                    type_of(body, type_env, expr_env)
                }
                _ => Err(TypeError::ExpectedExistentialType(ty1)),
            }
        }
    }
}
