import ProjMain
import CompactRigidity
import GeometryLocalTrace
import ActiveSlotMatching
import FlatSupportMarginal

/-!
# Audit the declarations actually reached by the compiled main proof

The traversal follows constants in both types and proof terms. It reports
declarations that directly contain `sorryAx`, rather than counting occurrences
of the word `sorry` in source comments or treating successful elaboration as
proof completion. The audit code does not introduce a mathematical axiom.
-/

open Lean Elab Command

namespace Q32Audit

private def projectName (n : Name) : Bool :=
  (n.toString.splitOn ".").contains "Q32"

private abbrev AuditState := NameSet × Array Name × Array Name

private partial def visit (env : Environment) (n : Name) : StateM AuditState Unit := do
  let (seen, names, leaves) ← get
  if seen.contains n then return
  set (seen.insert n, names.push n, leaves)
  match env.find? n with
  | none => pure ()
  | some info =>
      let bodyDeps := (info.value? true).map Expr.getUsedConstants |>.getD #[]
      if bodyDeps.contains ``sorryAx then
        modify fun (s, ns, ls) => (s, ns, ls.push n)
      for d in info.type.getUsedConstants ++ bodyDeps do
        if projectName d then visit env d

run_cmd do
  let env ← getEnv
  let (_, names, leaves) :=
    ((visit env ``Q32.poisson_mirror_escape).run (({} : NameSet), #[], #[])).2
  logInfo m!"AUDIT_LOCAL_DECLARATIONS {names.size}"
  logInfo m!"AUDIT_DIRECT_SORRY_LEAVES {leaves.size}"
  for n in leaves do logInfo m!"AUDIT_SORRY_LEAF {n}"
  for n in #[``Q32.origin_direction_average,
      ``Q32.Geometry.locally_finite_globalTrace_escape,
      ``Q32.Geometry.finite_globalTrace_escape,
      ``Q32.FlatSurface.compact_support_rigidity,
      ``Q32.SMeasure.direction_average_of_phase_null,
      ``Q32.SModel.activeSlot_equiv_of_counting_eq,
      ``Q32.ConfigurationEventSelection.selectedRaw,
      ``Q32.Billiard.trueEscape_iff_countable,
      ``Q32.BilliardRaw.measurable_state] do
    logInfo m!"AUDIT_REACHABLE {n} {names.contains n}"
  let axioms ← collectAxioms ``Q32.poisson_mirror_escape
  logInfo m!"AUDIT_MAIN_AXIOMS {axioms}"

end Q32Audit

#print axioms Q32.SMeasure.origin_bad_phase_null_of_stationary
#print axioms Q32.SMeasure.direction_average_of_phase_null
#print axioms Q32.Billiard.globalTrace_regular
#print axioms Q32.Billiard.position_realizes_globalTrace
#print axioms Q32.Billiard.regular_iff_globalTrace
#print axioms Q32.Billiard.globalTrace_unique
#print axioms Q32.ActiveSlotMatching.activeSlot_matching
#print axioms Q32.SModel.activeSlot_equiv_of_counting_eq
#print axioms Q32.SModel.rebox_activeSlots
#print axioms Q32.SModel.transport_configurationLaw
#print axioms Q32.SModel.poisson_ae_generalPosition
#print axioms Q32.SModel.configuration_representable_measurable
#print axioms Q32.SModel.configuration_unbounded_measurable
#print axioms Q32.ConfigurationEventSelection.exists_measurable_counting_section
#print axioms Q32.Billiard.trueEscape_iff_countable
#print axioms Q32.BilliardRawEvents.measurableSet_regular
#print axioms Q32.BilliardRawEvents.measurableSet_escape
#print axioms Q32.Geometry.globalTrace_wholeSegmentTruncation
#print axioms Q32.Geometry.globalTrace_of_wholeSegmentTruncations
#print axioms Q32.Geometry.globalTrace_mem_component_closure
#print axioms Q32.Geometry.TraceLocality.state_position_bound
#print axioms Q32.Geometry.TraceLocality.regularInitial_of_wholeSegmentTruncations
#print axioms Q32.Geometry.FiniteMirrorUnfolding.trapped_measurable
#print axioms Q32.Geometry.FiniteMirrorUnfolding.trapped_indicator_flowInvariant
#print axioms Q32.FlatSurface.memLp_two_of_memLp_top_ae_zero_off
#print axioms Q32.FlatSurface.flatMeasures_map_directionProj
#print axioms Q32.FlatSurface.surfaceArea_regular_finite_open_neighborhood
#print axioms Q32.FlatSurface.surfaceArea_cone_halfBall_lt_top
#print axioms Q32.FlatSurface.liouville_compact_base_lt_top
#print axioms Q32.FlatSurface.bounded_baseCompact_memLp_two
#print axioms Q32.FlatSurface.parallel_l2_modes_vanish
#print axioms Q32.FlatSurface.compact_support_rigidity
#print axioms Q32.TranslationTransfer.map_markedTranslation_intensity
#print axioms Q32.SModel.bad_probability_stationary
#print axioms Q32.poisson_mirror_escape
