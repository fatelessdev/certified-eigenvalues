/-
Copyright (c) 2026 Aditya Kumar Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aditya Kumar Singh
-/
import CertifiedEigenvalues

/-!
# Axiom audit

Run with `lake test`. For every declaration defined in a module of this library, including private
and automatically generated ones, this file collects the axioms it depends on. It fails if any lies
outside `propext`, `Classical.choice` and `Quot.sound`, and prints one line per theorem.
-/

open Lean Elab Command

/-- The axioms of Lean's standard classical foundation. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  let env ← getEnv
  let mut checked := 0
  let mut lines : Array String := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`CertifiedEigenvalues).isPrefixOf env.header.moduleNames[idx]! do continue
    let axs ← liftCoreM <| collectAxioms name
    checked := checked + 1
    for ax in axs do
      unless standardAxioms.contains ax do
        logError m!"{name} depends on the non-standard axiom {ax}"
    if info matches .thmInfo _ then
      unless name.isInternalDetail do
        let used := ", ".intercalate (axs.toList.map toString).mergeSort
        lines := lines.push s!"{name}: [{used}]"
  if lines.isEmpty then throwError "no theorems found: is the library built?"
  logInfo m!"{"\n".intercalate lines.toList.mergeSort}"
  logInfo m!"audited {checked} declarations ({lines.size} named theorems)"
