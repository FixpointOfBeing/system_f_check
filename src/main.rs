mod ast;
mod check;

use std::collections::HashMap;

use lalrpop_util::lalrpop_mod;

use crate::{
    ast::{Command, ExprEnv, GenSym, TypeEnv, recover_type, rename_expr},
    check::{simplify, type_of},
};
use rustyline::DefaultEditor;
lalrpop_mod!(pub parser);

fn process_command(
    command: &Command,
    gensym: &mut GenSym,
    toplevel_type_env: &mut TypeEnv,
    toplevel_expr_env: &mut ExprEnv,
) {
    match command {
        Command::Eval(expr) => {
            let mut bound_expr_var = HashMap::new();
            for (k, _) in toplevel_expr_env.iter() {
                bound_expr_var.insert(k.to_string(), k.to_string());
            }
            let mut bound_ty_var = HashMap::new();
            for (k, _) in toplevel_type_env.iter() {
                bound_ty_var.insert(k.to_string(), k.to_string());
            }
            let expr1 = rename_expr(gensym, expr, &mut bound_expr_var, &mut bound_ty_var);

            let mut type_env1 = toplevel_type_env.clone();
            let mut expr_env1 = toplevel_expr_env.clone();
            let res = type_of(&expr1, &mut type_env1, &mut expr_env1);
            match res {
                Ok(ty) => {
                    println!("{}", recover_type(gensym, &ty));
                }
                Err(e) => {
                    println!("Type Error: {}", e);
                    return;
                } 
            }
        }
        Command::TypeAlias(name, ty) => {
            // todo: rename
            let ty1 = simplify(ty, toplevel_type_env);
            toplevel_type_env.insert(name.to_string(), ty1);
        }
        Command::ExprAlias(name, expr) => {
            // todo: rename
            toplevel_expr_env.insert(name.to_string(), expr.clone());
        }
    }
}

fn repl() {
    let history_path = ".history.txt";
    let mut rl = DefaultEditor::new().unwrap();
    let mut toplevel_type_env = TypeEnv::new();
    let mut toplevel_expr_env = ExprEnv::new();
    let mut gensym = GenSym::new();
    rl.load_history(history_path).unwrap_or(());
    loop {
        let readline = rl.readline("λ> ");
        match readline {
            Ok(line) => {
                let line = line.trim();

                if line.is_empty() {
                    continue;
                }

                rl.add_history_entry(line).unwrap();
                rl.save_history(history_path).unwrap();
                match parser::CommandParser::new().parse(line.trim()) {
                    Ok(command) => {
                        process_command(
                            &command,
                            &mut gensym,
                            &mut toplevel_type_env,
                            &mut toplevel_expr_env,
                        );
                        println!()
                    }
                    Err(e) => println!("Parse Error: {}", e),
                }
            }
            Err(_) => {
                println!("Goodbye!");
                break;
            }
        }
    }
}
fn main() {
    repl();
}
