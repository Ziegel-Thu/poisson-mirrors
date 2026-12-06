import FiniteEscape
import Lean

open Lean Meta Elab Command
open Q32.Geometry

#print axioms finite_mirror_unfolding_exists

run_cmd liftTermElabM do
  let orig ← whnf (← mkConstWithFreshMVarLevels ``q32FiniteMirrorOriginalSignature)
  let actual ← getConstInfo ``finite_mirror_unfolding_exists
  unless (← isDefEq orig actual.type) do throwError "Exact finite mirror signature changed."
  match actual with
  | .thmInfo _ => pure ()
  | _ => throwError "The public finite mirror declaration is not a theorem."
  let allowed := [``propext,``Classical.choice,``Quot.sound]
  for n in (← Lean.collectAxioms ``finite_mirror_unfolding_exists) do
    unless allowed.contains n do throwError "Unexpected dependency: {n}"
  logInfo "Public finite_mirror_unfolding_exists verified at its original name and type."
