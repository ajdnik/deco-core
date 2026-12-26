import DecoModel

/-! Kernel dependency audit for the translated crate.

Walks everything declared in a `DecoModel` module, and in the library models it
adds, and fails if anything is an axiom, uses `sorry`, or depends on more than
Lean's standard logical axioms. -/

open Lean Elab Command

/-- The axioms the audit accepts. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_extracted_axioms" : command => do
  let env ← getEnv
  let ours := env.constants.fold (init := #[]) fun acc decl _ =>
    match env.getModuleIdxFor? decl with
    | some idx =>
      if (`DecoModel).isPrefixOf (env.header.moduleNames[idx.toNat]!) then acc.push decl else acc
    | none => acc
  let mut failures : Array MessageData := #[]
  for decl in ours do
    let extra := (← liftCoreM (collectAxioms decl)).filter (!allowedAxioms.contains ·)
    unless extra.isEmpty do
      failures := failures.push m!"{decl} depends on {extra.toList}"
  if ours.isEmpty then throwError "Nothing to audit."
  unless failures.isEmpty do
    throwError m!"Unexpected axioms:\n{MessageData.joinSep failures.toList "\n"}"
  logInfo m!"Audited {ours.size} declarations. No additional axioms."

#audit_extracted_axioms
