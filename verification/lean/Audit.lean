import DecoSpec

/-! Kernel dependency audit for the specification.

Walks every theorem declared in a `DecoSpec` module (public, private and
compiler-generated alike) and fails unless each depends only on Lean's standard
logical axioms. Nothing is listed by hand, so a new theorem cannot be left out. -/

open Lean Elab Command

/-- Axioms that mathlib's real analysis relies on and that the audit accepts. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `name` was declared in one of this project's modules. -/
def declaredInSpec (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx => (`DecoSpec).isPrefixOf (env.header.moduleNames[idx.toNat]!)
  | none => false

elab "#audit_spec_axioms" : command => do
  let env ← getEnv
  let theorems := env.constants.fold (init := #[]) fun acc name info =>
    match info with
    | .thmInfo _ => if declaredInSpec env name then acc.push name else acc
    | _ => acc
  let mut failures : Array MessageData := #[]
  let mut publicCount : Nat := 0
  for name in theorems do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter (!allowedAxioms.contains ·)
    unless extra.isEmpty do
      failures := failures.push m!"{name} depends on {extra.toList}"
    -- Public: written in the source and not private. Lemmas Lean generates for a
    -- structure or inductive have no source range; they are audited, not counted.
    let written := (← liftCoreM (findDeclarationRanges? name)).isSome
    if written && !isPrivateName name then
      publicCount := publicCount + 1
  unless failures.isEmpty do
    throwError m!"Unexpected axioms:\n{MessageData.joinSep failures.toList "\n"}"
  logInfo m!"Audited {theorems.size} theorems; {publicCount} public. No additional axioms."

#audit_spec_axioms
