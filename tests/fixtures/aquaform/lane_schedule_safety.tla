-------------------------- MODULE LaneScheduleSafety --------------------------
(*
  LaneScheduleSafety — models the schedulability promise the lane-scheduling
  graph makes (src/lane_graph.rs::parallel_waves, the `scheduling` JSON block)
  as a PROCESS: ready lanes are assigned in dependency order, each to the
  smallest wave that keeps its assigned conflict partners elsewhere, and every
  COMPLETED schedule satisfies the safety contract the Rust proptests pin over
  the Rust implementation:

    TypeOK           every wave sits in 0..PathLen and assignment is a subset
    DoneImpliesSafe  a COMPLETED assignment puts every dependency strictly
                     earlier and every file-conflicting pair in different waves
    EventuallyDone   the process always completes — the dependency DAG is
                     acyclic, and a ready lane's smallest feasible wave is
                     bounded by 1 + max(dependency waves) <= PathLen, so no
                     terminal behavior stalls short of Done

  Run with TLC (model bounds in lane_schedule_safety.cfg):
    java -jar tla2tools.jar -config lane_schedule_safety.cfg lane_schedule_safety.tla

  Expected output: "No error has been found."

  Java-only: TLC is the only checker for this artifact. The in-process witness
  for the same contract is the Rust proptest suite
  (`lane_graph::tests::parallel_waves_are_safe_and_complete` et al.), which a
  JVM-free CI box can still run; the two were written to agree (see
  README-lane-schedule.md).
*)
EXTENDS Integers, FiniteSets, TLC

CONSTANTS Lanes, Deps, Conflicts, PathLen

VARIABLES waves, assigned

(* The lanes sharing a file with l, symmetric. *)
ConflictsOf(l) == { c \in Lanes : <<l, c>> \in Conflicts \/ <<c, l>> \in Conflicts }

Done == assigned = Lanes

Ready(l) == l \notin assigned /\ \A d \in Deps[l] : d \in assigned

(* The smallest wave that keeps l's assigned dependents strictly earlier and
   its assigned conflict partners out of l's wave. CHOOSE is deterministic. *)
MinFeasibleWave(l) ==
    CHOOSE k \in 0..PathLen :
        /\ \A d \in Deps[l] : waves[d] < k
        /\ \A c \in ConflictsOf(l) : waves[c] # k

Init ==
    /\ waves = [l \in Lanes |-> 0]
    /\ assigned = {}

Next ==
    \E l \in Lanes : Ready(l) /\
        waves' = [waves EXCEPT ![l] = MinFeasibleWave(l)] /\
        assigned' = assigned \union {l}

TypeOK ==
    /\ assigned \subseteq Lanes
    /\ waves \in [Lanes -> 0..PathLen]

DoneImpliesSafe ==
    ~Done \/
        (   \A l \in Lanes, d \in Deps[l] : waves[d] < waves[l]
            /\ \A con \in Conflicts :
                \A a, b \in Lanes : (con = <<a, b>>) => waves[a] # waves[b])

EventuallyDone == <> Done

Spec == Init /\ [][Next]_waves

=============================================================================
