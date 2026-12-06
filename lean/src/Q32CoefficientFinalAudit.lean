import FourierParallelRegularity
import Q32ActualStokes
import Q32LocalizedModeEnergy
import Lean.Util.CollectAxioms

open Lean Elab Command
run_cmd do
  let targets := #[
    ``Q32.FlatSurface.FourierParallel.bounded_local_invariant_coefficient_estimate,
    ``Q32.FlatSurface.FourierParallel.bounded_local_invariant_has_derivativeModes,
    ``Q32.FlatSurface.FourierParallel.q32_compact_support_stokes,
    ``Q32.FlatSurface.FourierParallel.q32_safeSmoothingAxes]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in targets do
    let actual ← Lean.collectAxioms n
    unless actual.all (fun a => allowed.contains a) do
      throwError m!"Unexpected proof dependency for {n}: {actual}"
    logInfo m!"PASS {n}: {actual}"
