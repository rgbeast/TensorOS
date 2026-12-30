import Lean
import Lean.Replay

/-!
# Kernel replay of TensorOS

Adapted from TensorWightman v1.0.0, comparison/Replay.lean
(Copyright 2026 Grigory I. Rubtsov, Apache-2.0). This version checks
TensorOS and optionally the scalar and PC-141 clients in one replay.
Every client declaration must be safe. The verifier reads private and
public parts of split modules as well as single-file objects. It rechecks
reachable declarations from the pinned upstream sources and traverses the
axiom closure through the imported environment.
-/

open Lean

def readClient (m : Name) : IO ModuleData := do
  let file ← findOLean m
  let priv := OLeanLevel.private.adjustFileName file
  let split ← priv.pathExists
  let files := if split then #[file, OLeanLevel.server.adjustFileName file, priv] else #[file]
  let objects ← readModuleDataParts files
  let some (data, _) := objects.back? | throw <| IO.userError s!"No data for {m}"
  unless files.size == objects.size && data.isModule == split do
    throw <| IO.userError s!"Incomplete artifacts for {m}"
  return data

def checkClosure (env : Kernel.Environment) (roots : Array Name) : IO Unit := do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut used : Std.HashSet Name := {}
  let mut visited : Std.HashSet Name := {}
  let mut queue := roots
  while let some n := queue.back? do
    queue := queue.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some d := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
    if d.isUnsafe || d.isPartial then throw <| IO.userError s!"Non-safe dependency {n}"
    if d matches .axiomInfo _ then
      unless allowed.contains n do throw <| IO.userError s!"Unexpected axiom {n}"
      used := used.insert n
    for k in d.getUsedConstantsAsSet do
      if !visited.contains k then queue := queue.push k
  IO.println s!"Axioms in the full closure {allowed.filter (used.contains ·)}"

def liveImports (all support : Std.HashMap Name ConstantInfo) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut reached : Std.HashMap Name ConstantInfo := {}
  let mut queue := all.keys.toArray
  while let some n := queue.back? do
    queue := queue.pop
    if reached.contains n then continue
    let some c := (all[n]?).orElse (fun _ => support[n]?) | continue
    if c.isUnsafe || c.isPartial || (c matches .axiomInfo _) then
      throw <| IO.userError s!"Invalid project dependency {n}"
    reached := reached.insert n c
    for k in c.getUsedConstantsAsSet do
      if !reached.contains k then queue := queue.push k
    if let .inductInfo v := c then
      queue := (queue ++ v.all.toArray) ++ v.ctors.toArray
    if let .ctorInfo v := c then queue := queue.push v.induct
    if let .recInfo v := c then queue := queue ++ v.all.toArray
  return reached

def progress (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := (args.takeWhile (· != "--support")).map String.toName
  let aux := ((args.dropWhile (· != "--support")).drop 1).map String.toName
  let mods := names ++ aux
  if names.isEmpty || mods.eraseDups.length != mods.length then
    throw <| IO.userError "Expected distinct module names and at least one client"
  let mut baseImports : Array Import := #[]
  let mut all : Std.HashMap Name ConstantInfo := {}
  let mut support : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  for m in mods do
    let d ← readClient m
    for i in d.imports do
      -- The production scalar interface reaches one blanket import of
      -- Mathlib. Use individual imports as the base instead. Omitted
      -- constants are never assumed. A missing dependency fails replay.
      unless i.module == `Mathlib || mods.contains i.module || baseImports.any (·.module == i.module) do
        baseImports := baseImports.push i
    let client := names.contains m
    let mut own := 0
    for c in d.constants do
      if let some prev := (all[c.name]?).orElse (fun _ => support[c.name]?) then
        if prev != c then throw <| IO.userError s!"Conflict on {c.name}"
        continue
      if !client then
        support := support.insert c.name c
        continue
      if c.isUnsafe || c.isPartial then
        throw <| IO.userError s!"Unexpected non-safe declaration {c.name}"
      if c matches .axiomInfo _ then throw <| IO.userError s!"Client axiom {c.name}"
      all := all.insert c.name c
      if c matches .thmInfo _ then
        proofs := proofs + 1
        own := own + 1
    if client && own == 0 then throw <| IO.userError s!"Missing client proofs for {m}"
  let fresh ← liveImports all support
  progress s!"Client modules {names.length}, safe declarations {all.size}, theorem declarations {proofs}"
  progress "No client axioms, unsafe or partial declarations"
  progress s!"Additional external dependencies selected for replay {fresh.size - all.size}"
  if aux.contains `WightmanBridge then
    baseImports := baseImports.push { module := `Mathlib.Analysis.CStarAlgebra.Module.Constructions }
    baseImports := baseImports.push { module := `Mathlib.Algebra.Order.Archimedean.Real.Hom }
    baseImports := baseImports.push { module := `Mathlib.Analysis.LocallyConvex.AbsConvexOpen }
  if aux.contains `OSBridge then
    baseImports := baseImports.push { module := `Mathlib.Algebra.Lie.OfAssociative }
  let base := (← importModules baseImports {} 0 (leakEnv := true) (level := .private)).toKernelEnv
  let mut missing : Std.HashSet Name := {}
  for (n,c) in fresh.toList do
    if (base.find? n).isSome then throw <| IO.userError s!"Preloaded declaration {n}"
    for k in c.getUsedConstantsAsSet do
      if !fresh.contains k && (base.find? k).isNone then
        if !missing.contains k then progress s!"Missing dependency {k} of {n}"
        missing := missing.insert k
  if !missing.isEmpty then throw <| IO.userError s!"Missing {missing.size} declarations"
  progress "All direct dependencies present in the base or the replay set"
  let result ← base.replay fresh
  progress "Checking transitive dependencies"
  checkClosure result fresh.keys.toArray
  progress "TensorOS kernel replay passed"
