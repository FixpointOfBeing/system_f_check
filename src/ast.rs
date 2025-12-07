use std::{
    collections::{BTreeMap, HashMap},
    fmt,
};

#[derive(Debug, Clone)]
pub enum Type {
    TyBool,
    TyNat,
    TyArrow(Box<Type>, Box<Type>),
    TyRecord(BTreeMap<String, Type>),
    TyVar(String),
    TyAll(String, Box<Type>),  // Universal type
    TySome(String, Box<Type>), // Existential type
}

impl PartialEq for Type {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Type::TyBool, Type::TyBool) => true,
            (Type::TyNat, Type::TyNat) => true,
            (Type::TyArrow(arg1, ret1), Type::TyArrow(arg2, ret2)) => arg1 == arg2 && ret1 == ret2,
            (Type::TyRecord(fields1), Type::TyRecord(fields2)) => {
                if fields1.len() != fields2.len() {
                    return false;
                }
                for (k, v1) in fields1 {
                    match fields2.get(k) {
                        Some(v2) => {
                            if v1 != v2 {
                                return false;
                            }
                        }
                        None => return false,
                    }
                }
                true
            }
            (Type::TyVar(name1), Type::TyVar(name2)) => name1 == name2,
            (Type::TyAll(name1, ty1), Type::TyAll(name2, ty2)) => name1 == name2 && ty1 == ty2,
            (Type::TySome(name1, ty1), Type::TySome(name2, ty2)) => name1 == name2 && ty1 == ty2,
            _ => false,
        }
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Type::TyBool => write!(f, "Bool"),
            Type::TyNat => write!(f, "Nat"),
            Type::TyArrow(arg_ty, ret_ty) => write!(f, "{} -> {}", arg_ty, ret_ty),
            Type::TyRecord(fields) => {
                let mut field_strs = vec![];
                for (k, v) in fields {
                    field_strs.push(format!("{}: {}", k, v));
                }
                write!(f, "{{{}}}", field_strs.join(", "))
            }
            Type::TyVar(name) => write!(f, "{}", name),
            Type::TyAll(name, ty) => write!(f, "∀{}.{}", name, ty),
            Type::TySome(name, ty) => write!(f, "∃{}.{}", name, ty),
        }
    }
}
#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    Nat(usize),
    Bool(bool),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    IsZero(Box<Expr>),
    Succ(Box<Expr>),
    Record(BTreeMap<String, Expr>),
    Proj(Box<Expr>, String),
    Var(String),
    Abs(String, Type, Box<Expr>),
    App(Box<Expr>, Box<Expr>),
    Let(String, Box<Expr>, Box<Expr>),
    Ascribe(Box<Expr>, Type), // expr as T
    TyAbs(String, Box<Expr>), // forall T . expr
    TyApp(Box<Expr>, Type),   // expr [T]
    Pack(Type, Box<Expr>, Type),
    Unpack(String, String, Box<Expr>, Box<Expr>),
}

impl Expr {
    fn is_numeric_value(&self) -> bool {
        match self {
            Expr::Nat(_) => true,
            Expr::Succ(expr) => expr.is_numeric_value(),
            Expr::Bool(_) => false,
            Expr::If(..) => false,
            Expr::IsZero(..) => false,
            Expr::Record(..) => false,
            Expr::Proj(..) => false,
            Expr::Var(_) => false,
            Expr::Abs(..) => false,
            Expr::App(..) => false,
            Expr::Let(..) => false,
            Expr::Ascribe(..) => false,
            Expr::TyAbs(..) => false,
            Expr::TyApp(..) => false,
            Expr::Pack(..) => false,
            Expr::Unpack(..) => false,
        }
    }
    pub fn is_value(&self) -> bool {
        match self {
            Expr::Nat(_) => true,
            Expr::Bool(_) => true,
            Expr::Abs(..) => true,
            Expr::Record(fields) => fields.values().all(|e| e.is_value()),
            Expr::If(..) => false,
            Expr::IsZero(..) => false,
            Expr::Succ(..) => false,
            Expr::Proj(..) => false,
            Expr::Var(_) => false,
            Expr::App(..) => false,
            Expr::Let(..) => false,
            Expr::Ascribe(..) => false,
            Expr::TyAbs(..) => false,
            Expr::TyApp(..) => false,
            Expr::Pack(..) => false,
            Expr::Unpack(..) => false,
        }
    }
}
#[derive(Debug, Clone, PartialEq)]
pub enum Command {
    Eval(Expr),
    TypeAlias(String, Type),
    ExprAlias(String, Expr),
}

pub type TypeEnv = HashMap<String, Type>;

pub type ExprEnv = HashMap<String, Expr>;

pub struct GenSym {
    expr_var_counter: usize,
    expr_var_map: HashMap<String, String>,
    ty_var_counter: usize,
    ty_var_map: HashMap<String, String>,
}

impl GenSym {
    pub fn new() -> Self {
        GenSym {
            expr_var_counter: 0,
            expr_var_map: HashMap::new(),
            ty_var_counter: 0,
            ty_var_map: HashMap::new(),
        }
    }

    pub fn fresh_expr_var(&mut self, name: String) -> String {
        let new_name = format!("{}@{}", name, self.expr_var_counter);
        self.expr_var_map.insert(new_name.clone(), name);
        self.expr_var_counter += 1;
        new_name
    }

    pub fn fresh_type_var(&mut self, name: String) -> String {
        let new_name = format!("{}@{}", name, self.ty_var_counter);
        self.ty_var_map.insert(new_name.clone(), name);
        self.ty_var_counter += 1;
        new_name
    }
    pub fn recover_expr_var(&self, new_name: &String) -> String {
        match self.expr_var_map.get(new_name) {
            Some(original_name) => original_name.clone(),
            None => new_name.clone(),
        }
    }
    pub fn recover_type_var(&self, new_name: &String) -> String {
        match self.ty_var_map.get(new_name) {
            Some(original_name) => original_name.clone(),
            None => new_name.clone(),
        }
    }
}

pub fn rename_type(
    gensym: &mut GenSym,
    ty: &Type,
    bound_ty_var: &mut HashMap<String, String>,
) -> Type {
    match ty {
        Type::TyVar(name) => match bound_ty_var.get(name) {
            Some(new_name) => Type::TyVar(new_name.clone()),
            None => {
                let new_name = gensym.fresh_type_var(name.clone());
                bound_ty_var.insert(name.clone(), new_name.clone());
                Type::TyVar(new_name)
            }
        },
        Type::TyArrow(arg_ty, ret_ty) => Type::TyArrow(
            Box::new(rename_type(gensym, arg_ty, bound_ty_var)),
            Box::new(rename_type(gensym, ret_ty, bound_ty_var)),
        ),
        Type::TyRecord(fields) => {
            let mut new_fields = BTreeMap::new();
            for (k, v) in fields {
                new_fields.insert(k.clone(), rename_type(gensym, v, bound_ty_var));
            }
            Type::TyRecord(new_fields)
        }
        Type::TyBool => Type::TyBool,
        Type::TyNat => Type::TyNat,
        Type::TyAll(name, ty1) => {
            let name1 = gensym.fresh_type_var(name.to_string());
            bound_ty_var.insert(name.clone(), name1.clone());
            Type::TyAll(name1, Box::new(rename_type(gensym, ty1, bound_ty_var)))
        }
        Type::TySome(name, ty1) => {
            let name1 = gensym.fresh_type_var(name.to_string());
            bound_ty_var.insert(name.clone(), name1.clone());
            Type::TySome(name1, Box::new(rename_type(gensym, ty1, bound_ty_var)))
        }
    }
}

// origin name -> new name
// for toplevel name (type name = ..., def name = ...) : name -> name
pub fn rename_expr(
    gensym: &mut GenSym,
    expr: &Expr,
    bound_expr_var: &mut HashMap<String, String>,
    bound_ty_var: &mut HashMap<String, String>,
) -> Expr {
    match expr {
        Expr::Nat(n) => Expr::Nat(*n),
        Expr::Bool(b) => Expr::Bool(*b),
        Expr::If(pred, conseq, alt) => Expr::If(
            Box::new(rename_expr(gensym, pred, bound_expr_var, bound_ty_var)),
            Box::new(rename_expr(gensym, conseq, bound_expr_var, bound_ty_var)),
            Box::new(rename_expr(gensym, alt, bound_expr_var, bound_ty_var)),
        ),
        Expr::IsZero(expr1) => Expr::IsZero(Box::new(rename_expr(
            gensym,
            expr1,
            bound_expr_var,
            bound_ty_var,
        ))),
        Expr::Succ(expr1) => Expr::Succ(Box::new(rename_expr(
            gensym,
            expr1,
            bound_expr_var,
            bound_ty_var,
        ))),
        Expr::Record(fields) => {
            let mut new_fields = BTreeMap::new();
            for (k, v) in fields {
                new_fields.insert(
                    k.clone(),
                    rename_expr(gensym, v, bound_expr_var, bound_ty_var),
                );
            }
            Expr::Record(new_fields)
        }
        Expr::Proj(expr1, name) => Expr::Proj(
            Box::new(rename_expr(gensym, expr1, bound_expr_var, bound_ty_var)),
            name.clone(),
        ),
        Expr::Var(name) => match bound_expr_var.get(name) {
            Some(new_name) => Expr::Var(new_name.clone()),
            None => panic!("unbound variable: {}", name),
        },
        Expr::Abs(param, ty, body) => {
            let param1 = gensym.fresh_expr_var(param.to_string());
            let ty1 = rename_type(gensym, ty, bound_ty_var);
            bound_expr_var.insert(param.clone(), param1.clone());
            Expr::Abs(
                param1,
                ty1,
                Box::new(rename_expr(gensym, body, bound_expr_var, bound_ty_var)),
            )
        }
        Expr::App(func, arg) => {
            let mut bound_expr_var1 = bound_expr_var.clone();
            let mut bound_ty_var1 = bound_ty_var.clone();
            let func1 = rename_expr(gensym, func, &mut bound_expr_var1, &mut bound_ty_var1);
            let arg1 = rename_expr(gensym, arg, bound_expr_var, bound_ty_var);
            Expr::App(Box::new(func1), Box::new(arg1))
        }
        Expr::Let(binding, rhs, body) => {
            let mut bound_expr_var1 = bound_expr_var.clone();
            let mut bound_ty_var1 = bound_ty_var.clone();
            let rhs1 = rename_expr(gensym, rhs, &mut bound_expr_var1, &mut bound_ty_var1);

            let binding1 = gensym.fresh_expr_var(binding.to_string());
            bound_expr_var.insert(binding.clone(), binding1.clone());
            let body1 = rename_expr(gensym, body, bound_expr_var, bound_ty_var);
            Expr::Let(binding1, Box::new(rhs1), Box::new(body1))
        }
        Expr::Ascribe(expr1, ty) => {
            let ty1 = rename_type(gensym, ty, bound_ty_var);
            let expr2 = rename_expr(gensym, expr1, bound_expr_var, bound_ty_var);
            Expr::Ascribe(Box::new(expr2), ty1)
        }
        Expr::TyAbs(name, expr) => {
            let name1 = gensym.fresh_type_var(name.to_string());
            bound_ty_var.insert(name.clone(), name1.clone());
            let expr1 = rename_expr(gensym, expr, bound_expr_var, bound_ty_var);
            Expr::TyAbs(name1, Box::new(expr1))
        }
        Expr::TyApp(expr, ty) => {
            let ty1 = rename_type(gensym, ty, bound_ty_var);
            let expr1 = rename_expr(gensym, expr, bound_expr_var, bound_ty_var);
            Expr::TyApp(Box::new(expr1), ty1)
        }
        Expr::Pack(ty, expr1, ty1) => {
            // pack (ty, expr) as ty1
            let ty2 = rename_type(gensym, ty, bound_ty_var);
            let ty3 = rename_type(gensym, ty1, bound_ty_var);
            let expr2 = rename_expr(gensym, expr1, bound_expr_var, bound_ty_var);
            Expr::Pack(ty2, Box::new(expr2), ty3)
        }
        Expr::Unpack(ty_name, var_name, expr1, expr2) => {
            // let (*ty_name, var_name*) = expr1 in expr2
            let mut bound_expr_var1 = bound_expr_var.clone();
            let mut bound_ty_var1 = bound_ty_var.clone();
            let expr1_renamed =
                rename_expr(gensym, expr1, &mut bound_expr_var1, &mut bound_ty_var1);
            let ty_name1 = gensym.fresh_type_var(ty_name.to_string());
            bound_ty_var.insert(ty_name.clone(), ty_name1.clone());
            let var_name1 = gensym.fresh_expr_var(var_name.to_string());
            bound_expr_var.insert(var_name.clone(), var_name1.clone());
            let expr2_renamed = rename_expr(gensym, expr2, bound_expr_var, bound_ty_var);
            Expr::Unpack(
                ty_name1,
                var_name1,
                Box::new(expr1_renamed),
                Box::new(expr2_renamed),
            )
        }
    }
}
pub fn recover_type(gensym: &GenSym, ty: &Type) -> Type {
    match ty {
        Type::TyVar(name) => {
            let original_name = gensym.recover_type_var(name);
            Type::TyVar(original_name)
        }
        Type::TyArrow(arg_ty, ret_ty) => Type::TyArrow(
            Box::new(recover_type(gensym, arg_ty)),
            Box::new(recover_type(gensym, ret_ty)),
        ),
        Type::TyRecord(fields) => {
            let mut new_fields = BTreeMap::new();
            for (k, v) in fields {
                new_fields.insert(k.clone(), recover_type(gensym, v));
            }
            Type::TyRecord(new_fields)
        }
        Type::TyBool => Type::TyBool,
        Type::TyNat => Type::TyNat,
        Type::TyAll(name, ty1) => {
            let original_name = gensym.recover_type_var(name);
            Type::TyAll(original_name, Box::new(recover_type(gensym, ty1)))
        }
        Type::TySome(name, ty1) => {
            let original_name = gensym.recover_type_var(name);
            Type::TySome(original_name, Box::new(recover_type(gensym, ty1)))
        }
    }
}

pub fn recover_expr(gensym: &GenSym, expr: &Expr) -> Expr {
    match expr {
        Expr::Nat(n) => Expr::Nat(*n),
        Expr::Bool(b) => Expr::Bool(*b),
        Expr::If(pred, conseq, alt) => Expr::If(
            Box::new(recover_expr(gensym, pred)),
            Box::new(recover_expr(gensym, conseq)),
            Box::new(recover_expr(gensym, alt)),
        ),
        Expr::IsZero(expr1) => Expr::IsZero(Box::new(recover_expr(gensym, expr1))),
        Expr::Succ(expr1) => Expr::Succ(Box::new(recover_expr(gensym, expr1))),
        Expr::Record(fields) => {
            let mut new_fields = BTreeMap::new();
            for (k, v) in fields {
                new_fields.insert(k.clone(), recover_expr(gensym, v));
            }
            Expr::Record(new_fields)
        }
        Expr::Proj(expr1, name) => Expr::Proj(Box::new(recover_expr(gensym, expr1)), name.clone()),
        Expr::Var(name) => {
            let original_name = gensym.recover_expr_var(name);
            Expr::Var(original_name)
        }
        Expr::Abs(param, ty, body) => {
            let original_param = gensym.recover_expr_var(param);
            let body1 = recover_expr(gensym, body);
            let ty1 = recover_type(gensym, ty);
            Expr::Abs(original_param, ty1, Box::new(body1))
        }
        Expr::App(func, arg) => {
            let func1 = recover_expr(gensym, func);
            let arg1 = recover_expr(gensym, arg);
            Expr::App(Box::new(func1), Box::new(arg1))
        }
        Expr::Let(binding, rhs, body) => {
            let original_binding = gensym.recover_expr_var(binding);
            let rhs1 = recover_expr(gensym, rhs);
            let body1 = recover_expr(gensym, body);
            Expr::Let(original_binding, Box::new(rhs1), Box::new(body1))
        }
        Expr::Ascribe(expr1, ty) => {
            let expr2 = recover_expr(gensym, expr1);
            let ty1 = recover_type(gensym, ty);
            Expr::Ascribe(Box::new(expr2), ty1)
        }
        Expr::TyAbs(name, expr) => {
            let original_name = gensym.recover_type_var(name);
            let expr1 = recover_expr(gensym, expr);
            Expr::TyAbs(original_name, Box::new(expr1))
        }
        Expr::TyApp(expr, ty) => {
            let expr1 = recover_expr(gensym, expr);
            let ty1 = recover_type(gensym, ty);
            Expr::TyApp(Box::new(expr1), ty1)
        }
        Expr::Pack(ty, expr1, ty1) => {
            let ty2 = recover_type(gensym, ty);
            let ty3 = recover_type(gensym, ty1);
            let expr2 = recover_expr(gensym, expr1);
            Expr::Pack(ty2, Box::new(expr2), ty3)
        }
        Expr::Unpack(ty_name, var_name, expr1, expr2) => {
            let original_ty_name = gensym.recover_type_var(ty_name);
            let original_var_name = gensym.recover_expr_var(var_name);
            let expr1_renamed = recover_expr(gensym, expr1);
            let expr2_renamed = recover_expr(gensym, expr2);
            Expr::Unpack(
                original_ty_name,
                original_var_name,
                Box::new(expr1_renamed),
                Box::new(expr2_renamed),
            )
        }
    }
}
