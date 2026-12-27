import Lean.Replay
/-! Standalone checker. The frontier contains declaration names, starting
    with the public results. Reject every axiom outside Lean's usual three,
    then check the reachable declarations against an empty kernel. -/
open Lean

def roots : List Name :=
  [`CakePrecision.high_precision_theta, `CakePrecision.general_bounds,
   `CakePrecision.refined_upper,
   `CakePrecision.sharp_bounds,
   `CakePrecision.fixed_power,
   `CakePrecision.endpoint_upper,
   `CakePrecision.cubic_endpoint,
   `CakePrecision.half_free,
   `CakePrecision.attained, `CakePrecision.upper_history, `CakePrecision.lower_rate,
   `CakePrecision.pair_lower, `CakePrecision.needs_every_agent, `CakePrecision.lower_rate_all,
   `CakePrecision.lower_bits, `CakePrecision.Bounded.halts, `CakePrecision.UniqueCuts.leftmost,
   `CakeAudit.paper_bounds, `CakeAudit.density_lower,
   `CakeAudit.general_paper_bounds, `CakeAudit.nonempty_inputs]

def permitted : List Name := [`propext, `Classical.choice, `Quot.sound]

def collect (env : Kernel.Environment) : IO (Std.HashMap Name ConstantInfo) := do
  let mut pending := roots
  let mut found : Std.HashMap Name ConstantInfo := {}
  while !pending.isEmpty do
    let name :: rest := pending | break
    pending := rest
    if found.contains name then continue
    let some info := env.find? name | throw (IO.userError s!"Unresolved declaration {name}")
    if info.isUnsafe || info.isPartial then throw (IO.userError s!"Unsafe declaration {name}")
    found := found.insert name info
    match info with
    | .axiomInfo _ =>
      unless permitted.contains name do throw (IO.userError s!"Unexpected axiom {name}")
      IO.println s!"Permitted axiom {name}"
    | .inductInfo d => pending := d.all ++ pending
    | .quotInfo _ => pending := `Quot :: pending
    | _ => pure ()
    for dep in info.getUsedConstantsAsSet do
      if !found.contains dep then pending := dep :: pending
  return found

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let source ← importModules #[{ module := `Audit }] {}
  let closure ← collect source.toKernelEnv
  IO.println s!"Replaying {closure.size} declarations with Lean {Lean.versionString}"
  (← IO.getStdout).flush
  -- Quot generates these operations inside the kernel.
  let generated := [`Quot.mk, `Quot.lift, `Quot.ind]
  let entries := generated.foldl (fun ds key => ds.erase key) closure
  let empty ← mkEmptyEnvironment
  let checked ← empty.toKernelEnv.replay entries
  for name in roots ++ generated do
    let some original := closure[name]? | throw (IO.userError s!"Missing {name}")
    unless checked.find? name == some original do throw (IO.userError s!"Mismatch at {name}")
    IO.println s!"Verified {name}"
