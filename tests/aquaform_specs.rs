//! The two LaunchDarkly aquaform specs the cfg's expression-valued
//! CONSTANTS gated (`tests/fixtures/aquaform/`, from
//! `crates/aquamodel/formal/`): `Deps` is a function whose body is a `CASE`,
//! and every constant is bound while the whole model stays closed at load.
//! Both check clean end to end: migration as the invariant-only spec it is
//! (deadlock suppressed by its own cfg), and the lane spec under the upstream
//! fairness fix the first real checker run demanded — the stuttering glyph
//! spans both variables and `Spec` carries the WF conjunct (the pre-fix
//! artifact and its stuttering counterexample are preserved in the
//! fixtures' history; see fixtures.README.md).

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
    // safety space is what they give, and both invariants hold. Under the
    // spec's own fairness (the upstream fix), the temporal property is also
    // proven over every fair behavior — including through the expression
    // grammar and the SPECIFICATION binding that carries it.
    let (code, out) = check(&dir, "lane_schedule_safety");
    assert!(out.contains("No error has been found"), "{out}");
    assert!(out.contains("liveness: all properties checked"), "{out}");
    assert!(out.contains("8 distinct states found"), "the constants give the space they give: {out}");
    assert_eq!(code, Some(0), "{out}");
}
