# fixtures — two LaunchDarkly aquaform specs

`lane_schedule_safety.*` and `migration.*` are taken from the LaunchDarkly
aquaform repository (`crates/aquamodel/formal/`, MIT licensed), with the src
paths unchanged: `lane_schedule_safety.tla` + `lane_schedule_safety.cfg` |
`migration.tla` + `migration.cfg`. Both cfgs gained `CHECK_DEADLOCK FALSE`:
the lane scheduler terminates (the completed schedule has no ready lane left,
so the search would otherwise call the state it exists to reach a dead one),
and migration is the invariant-only spec it documents (`Next == FALSE`, so no
behavior has a step to take and deadlock is not a property under check but a
constant of the model). Running either spec end-to-end drives the cfg's
expression-valued `CONSTANTS` end to end — migration binds
`Addrs = {a1, a2, a3}` (a set of model values), the lane spec binds
`Deps = [l \in {1, 2, 3, 4} |-> CASE l = 2 -> {1} [] l = 3 -> {2} [] OTHER -> {}]`,
a function of a `CASE` body. On the lane spec as its repository gives it,
tla-mc reports what TLC's own semantics give: `TypeOK` and `DoneImpliesSafe`
hold, and `PROPERTY EventuallyDone` is violated — the behavior that stutters
forever at the initial state never reaches `Done`, and a bare `Spec ==
Init /\ [][Next]_waves` admits it. The promise the doc statement makes ("the
process always completes") is the fair-process one a TLA+ spec makes with
`WF_waves(Next)` added to `Spec`; adding fairness is the spec's call, not
tla-mc's, and is the one check the cfg as given cannot carry.
