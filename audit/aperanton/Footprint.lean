import Replay

/-!
# Which selected modules contribute to each proof?

Read every public and private part of the isolated build. Follow names in
types and values using the same inductive closure as the main replay.
Report compiler-generated unsafe or partial declarations separately. No such
declaration may be reached from any of the replay roots.
-/

open Lean

def proofFootprint : IO Unit := do
  let names := (← IO.FS.lines "modules.txt").map String.toName
  let targets := (← IO.FS.lines "roots.txt").map String.toName
  let mut table : Std.HashMap Name ConstantInfo := {}
  let mut owners : Std.HashMap Name Name := {}
  let mut client : Std.HashMap Name ConstantInfo := {}
  let mut safe : Std.HashMap Name ConstantInfo := {}
  let mut imports : Array Import := #[]
  for m in names do
    let d ← readClient m
    for dep in d.imports do
      unless names.contains dep.module || imports.any (·.module == dep.module) do
        imports := imports.push dep
    let mut theorems := 0
    let mut total := 0
    let mut generated := 0
    for c in d.constants do
      if let some prev := table[c.name]? then
        if prev != c then throw <| IO.userError s!"Conflict on {c.name}"
        continue
      if c matches .axiomInfo _ then
        throw <| IO.userError s!"Invalid declaration {c.name}"
      table := table.insert c.name c
      owners := owners.insert c.name m
      if m == `Composition then client := client.insert c.name c
      if c.isUnsafe || c.isPartial then
        if c matches .thmInfo _ then throw <| IO.userError s!"Unsafe theorem {c.name}"
        IO.println s!"generated\t{m}\t{c.name}\t{c.isUnsafe}\t{c.isPartial}"
        generated := generated + 1
      else
        safe := safe.insert c.name c
        if c matches .thmInfo _ then theorems := theorems + 1
        total := total + 1
    IO.println s!"module\t{m}\t{total}\t{theorems}\t{generated}"
  let emit := fun (title : String) (roots : Std.HashMap Name ConstantInfo) => do
    let live ← liveImports roots table
    let mut counts : Std.HashMap Name Nat := {}
    for k in live.keys do
      let some m := owners[k]? | throw <| IO.userError s!"No owner of {k}"
      counts := counts.insert m (counts.getD m 0 + 1)
    let row := String.intercalate "\t" (names.toList.map fun m => toString (counts.getD m 0))
    IO.println s!"live\t{title}\t{row}"
  emit "Composition" client
  for n in targets do
    let some c := table[n]? | throw <| IO.userError s!"Missing root {n}"
    emit n.toString ((∅ : Std.HashMap Name ConstantInfo).insert n c)
  if ← System.FilePath.pathExists "inventory-only" then return
  let full ← liveImports safe table
  unless full.size == safe.size do throw <| IO.userError "Inconsistent safe closure"
  let base := (← importModules imports {} 0 (leakEnv := true) (level := .private)).toKernelEnv
  for (n, c) in full.toList do
    if (base.find? n).isSome then throw <| IO.userError s!"Preloaded declaration {n}"
    for k in c.getUsedConstantsAsSet do
      if !full.contains k && (base.find? k).isNone then
        throw <| IO.userError s!"Missing dependency {k} of {n}"
  let result ← base.replay full
  checkClosure result full.keys.toArray
  IO.println s!"Replayed every safe declaration in the selection and client ({full.size})"

#eval proofFootprint
