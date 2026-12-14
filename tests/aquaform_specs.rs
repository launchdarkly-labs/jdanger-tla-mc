//! The two LaunchDarkly aquaform specs the cfg's expression-valued
//! CONSTANTS gated (`tests/fixtures/aquaform/`, from
//! `crates/aquamodel/formal/`): `Deps` is a function whose body is a `CASE`,
//! and every constant is bound while the whole model stays closed at load.
//! migration checks clean end to end; the lane spec's invariants hold and
//! its `PROPERTY EventuallyDone` reports the verdict its own TLA+ gives —
//! the forever-stuttering behavior at the initial state, which a bare
//! `Spec == Init /\ [][Next]_waves` admits (fixtures.README.md has the
//! whole of it: adding `WF_waves(Next)` is the spec's call, not tla-mc's).

use std::path::{Path, PathBuf};
use std::process::Command;

const FIXTURES: &str = "tests/fixtures/aquaform";

fn check(dir: &Path, spec: &str) -> (Option<i32>, String) {
    let o = Command::new(env!("CARGO_BIN_EXE_tla-mc"))
        .current_dir(dir)
        .args([
            "-workers",
            "2",
            "-metadir",
            dir.join(format!("md-{spec}")).to_str().unwrap(),
            "-config",
            &format!("{spec}.cfg"),
            &format!("{spec}.tla"),
        ])
        .output()
        .expect("spawn");
    (o.status.code(), String::from_utf8_lossy(&o.stdout).into_owned() + &String::from_utf8_lossy(&o.stderr))
}

#[test]
fn both_aquaform_specs_check_end_to_end() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("aquaform-fixtures");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for f in ["lane_schedule_safety.tla", "lane_schedule_safety.cfg", "migration.tla", "migration.cfg"] {
        std::fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join(FIXTURES).join(f), dir.join(f)).unwrap();
    }

    // the invariant-only spec: clean, with the cfg's own deadlock suppression
    let (code, out) = check(&dir, "migration");
    assert!(out.contains("No error has been found"), "migration: {out}");
    assert!(out.contains("1 distinct states found"), "no behavior, the initial state only: {out}");
    assert_eq!(code, Some(0), "migration: {out}");

    // the scheduler's constants are exactly the cfg's expression values: the
    // safety space is what they give, and both invariants hold. The verdict
    // on EventuallyDone is the one the spec's own TLA+ gives, not a refusal
    // and not a tla-mc artifact.
    let (code, out) = check(&dir, "lane_schedule_safety");
    assert!(out.contains("Temporal property EventuallyDone is violated"), "{out}");
    assert!(out.contains("State 2: Stuttering"), "the counterexample is the stutter at the initial state: {out}");
    assert!(!out.contains("Invariant"), "no invariant is touched: {out}");
    assert!(out.contains("8 distinct states found"), "the constants give the space they give: {out}");
    assert_eq!(code, Some(12), "{out}");
}
