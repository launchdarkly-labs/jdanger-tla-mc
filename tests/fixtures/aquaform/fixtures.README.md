# fixtures — two LaunchDarkly aquaform specs

`lane_schedule_safety.*` and `migration.*` are taken from the LaunchDarkly
aquaform repository (`crates/aquamodel/formal/`, MIT licensed), vendored at
the revision where the upstream fairness fix landed (2026-12-14, the pipeline
this fork feeds: `make formal` in aquaform). The src paths are unchanged:
`lane_schedule_safety.tla` + `lane_schedule_safety.cfg` | `migration.tla` +
`migration.cfg`.

Both cfgs carry `CHECK_DEADLOCK FALSE`: the lane scheduler terminates (the
completed schedule has no ready lane left, so default deadlock reporting would
call the state the model exists to reach a dead one), and migration is the
invariant-only spec it documents (`Next == FALSE`, so no behavior has a step to
take and deadlock is not a property under check but a constant of the model).

Running either spec end to end drives the cfg's expression-valued `CONSTANTS`
end to end — migration binds `Addrs = {a1, a2, a3}` (a set of model values), the
lane spec binds
`Deps = [l \in {1, 2, 3, 4} |-> CASE l = 2 -> {1} [] l = 3 -> {2} [] OTHER -> {}]`,
a function whose body is a `CASE`.

History worth keeping: on the lane spec AS ITS REPOSITORY ORIGINALLY GAVE IT
(`[][Next]_waves`, no fairness conjunct), both TLC semantics and tla-mc refute
`PROPERTY EventuallyDone` — assigning a lane at its already-recorded wave 0
leaves `waves` unchanged, so that scheduler step reads as stuttering, the
forever-stuttering initial-state behavior is legal, and `<>Done` fails
("State 2: Stuttering"). Upstream aquaform fixed the artifact the same day the
first real checker run surfaced the counterexample: the stuttering glyph now
spans both variables and `Spec` carries `WF_<<waves, assigned>>(Next)`, bound
through `SPECIFICATION` (TLC's INIT/NEXT cfg mode cannot carry a temporal
conjunct). These fixtures are that fixed revision; both specs check clean,
which is what the test below asserts.
