//! A cfg `CONSTANTS` binding is any TLA+ expression TLC accepts: a function
//! whose body is a `CASE`, a call of the spec's own operator, a constant
//! bound later in the file (TLC closes the whole model before it evaluates
//! constants), and a name nothing builds on, which is the model value it
//! names. Each check binds values so a wrong binding breaks the invariant —
//! a binding that silently skipped would too.

use std::path::{Path, PathBuf};
use std::process::Command;

const EXPR_SPEC: &str = r#"---- MODULE CfgExpr ----
EXTENDS Naturals
CONSTANTS LamSimple, CaseFun, Dep2, Tagged

\* an operator the cfg values may call
Times2(n) == n * 2

VARIABLE x
Init == x = 0
Next == UNCHANGED x

\* a bound function, whatever body it came with, is the value it evaluates to
LamBound == LamSimple[1] = 2 /\ LamSimple[4] = 8
CaseBound == CaseFun[4] = 8 /\ CaseFun[1] = 2
\* Dep2 names LamSimple, bound after it in the cfg
LaterBound == Called = 10 /\ Dep2[3] = 6
\* a name of a cfg value that builds on nothing is the model value of its name
ModelBound == Tagged[1] = Tagged[2] /\ Tagged[1] # Called

\* the binding did bind: a wrong value is caught, not ignored
Wrong == LamSimple[1] = 3
====
"#;

// `Called` is drawn without its parentheses, `Tagged` makes a model value of
// the name `From`: the shapes a cfg value can take and take values from.
const GOOD_CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n\
INVARIANT LamBound\nINVARIANT CaseBound\nINVARIANT LaterBound\nINVARIANT ModelBound\n\
CONSTANTS\n\
  Dep2 = [i \\in DOMAIN LamSimple |-> LamSimple[i]]\n\
  Called = Times2(5)\n\
  LamSimple = [k \\in {1, 3, 4} |-> Times2(k)]\n\
  CaseFun = [k \\in {1, 3, 4} |-> CASE k = 4 -> 8 [] OTHER -> Times2(k)]\n\
  Tagged = [k \\in {1, 2} |-> From]\n";

const WRONG_CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Wrong\n\
CONSTANTS\n\
  Called = Times2(5)\n\
  Dep2 = [i \\in DOMAIN LamSimple |-> LamSimple[i]]\n\
  LamSimple = [k \\in {1, 3, 4} |-> Times2(k)]\n\
  CaseFun = [k \\in {1, 3, 4} |-> CASE k = 4 -> 8 [] OTHER -> Times2(k)]\n\
  Tagged = [k \\in {1, 2} |-> From]\n";

#[test]
fn a_cfg_binds_functions_a_case_a_later_constant_and_a_call() {
    let dir = fresh("cfg-expression-constants", "CfgExpr.tla", EXPR_SPEC);

    std::fs::write(dir.join("good.cfg"), GOOD_CFG).unwrap();
    let (code, out) = run(&dir, "CfgExpr.tla", "good", None);
    assert!(out.contains("No error has been found"), "{out}");
    assert_eq!(code, Some(0), "{out}");

    // the same through the closure compiler
    let (code, out) = run(&dir, "CfgExpr.tla", "good", Some("closure"));
    assert!(out.contains("No error has been found"), "{out}");
    assert_eq!(code, Some(0), "{out}");

    // the constants are what the cfg binds: a wrong value is a violation
    std::fs::write(dir.join("wrong.cfg"), WRONG_CFG).unwrap();
    let (code, out) = run(&dir, "CfgExpr.tla", "wrong", None);
    assert!(out.contains("Invariant Wrong is violated"), "{out}");
    assert_eq!(code, Some(12), "{out}");
}

const BAD_SHAPE_CFG: &str = "INIT Init\nNEXT Next\nCONSTANTS\n  X = [1]\n";

#[test]
fn a_value_that_is_no_expression_reports_the_error_it_always_did() {
    let dir = fresh("cfg-expression-error", "CfgExpr.tla", EXPR_SPEC);
    std::fs::write(dir.join("badshape.cfg"), BAD_SHAPE_CFG).unwrap();
    let (code, out) = run(&dir, "CfgExpr.tla", "badshape", None);
    assert!(out.contains("bad cfg value"), "the message stays, at the value's first token: {out}");
    assert_eq!(code, Some(2), "{out}");
}

const PRIM_SPEC: &str = r#"---- MODULE CfgPrim ----
EXTENDS Naturals
CONSTANTS N, Neg, B, S, SS, T, Name, Vs

VARIABLE x
Init == x = 0
Next == UNCHANGED x

PrimBound == N = 2 /\ Neg = -1 /\ B /\ Name = "ok"
    /\ S = {1, 2} /\ SS = {{1}, {2}} /\ T = <<1, 2>>
====
"#;

const PRIMS_CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT PrimBound\n\
CONSTANTS\n\
  N = 2\n\
  Neg = -1\n\
  B = TRUE\n\
  S = {1, 2}\n\
  SS = {{1}, {2}}\n\
  T = <<1, 2>>\n\
  Name = \"ok\"\n\
  Vs = {a1, a2}\n";

#[test]
fn the_primitive_kernels_bind_as_they_always_did() {
    let dir = fresh("cfg-expression-prims", "CfgPrim.tla", PRIM_SPEC);
    std::fs::write(dir.join("prims.cfg"), PRIMS_CFG).unwrap();
    let (code, out) = run(&dir, "CfgPrim.tla", "prims", None);
    assert!(out.contains("No error has been found"), "{out}");
    assert_eq!(code, Some(0), "{out}");
}

fn fresh(which: &str, spec: &str, src: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(which);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join(spec), src).unwrap();
    dir
}

fn run(dir: &Path, spec: &str, cfg: &str, engine: Option<&str>) -> (Option<i32>, String) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_tla-mc"));
    cmd.current_dir(dir);
    if let Some(e) = engine {
        cmd.args(["-engine", e]);
    }
    let o = cmd
        .args([
            "-workers",
            "2",
            "-metadir",
            dir.join(format!("md-{cfg}")).to_str().unwrap(),
            "-config",
            &format!("{cfg}.cfg"),
            spec,
        ])
        .output()
        .expect("spawn");
    (o.status.code(), String::from_utf8_lossy(&o.stdout).into_owned() + &String::from_utf8_lossy(&o.stderr))
}
