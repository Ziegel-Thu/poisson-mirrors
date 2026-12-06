import Q32MainReleaseAudit
import Q32AllPhaseRegularity
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[``Q32.poisson_mirror_escape,
      ``Q32.EndFree.ae_actual_full_domain,
      ``Q32.EndFree.component_ae_globalTrace,
      ``Q32.EndFree.finite_all_components_trace,
      ``Q32.EndFree.ae_fullPhase_globalTrace,
      ``Q32.ae_globalTrace_all_phases,
      ``Q32.poisson_ae_regular_all_phases] do
    let deps ← collectAxioms n
    unless deps.all (fun a => allowed.contains a) do
      throwError m!"Unapproved proof dependency for {n}: {deps}"
    logInfo m!"Q32_FULL_ACCEPTED {n} {deps.toList}"
