import BilliardRawStepMeasurable
import BilliardEscapeCriteria

/-!
# Borel regularity and escape for the actual Raw recursion

The event uses natural clock thresholds, natural state indices and stored
state positions. The equivalence with the original real-time definition is
proved in BilliardEscapeCriteria, including genuine free rays.
-/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal

namespace Q32.BilliardRawEvents
open PoissonModel Billiard

theorem measurableSet_free_state (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    MeasurableSet {q : Raw × Phase |
      (state (RandomBilliard.environment ε hε q.1) q.2 n).status = .free} :=
  (BilliardRaw.measurable_state_status ε hε n) (measurableSet_singleton _)

theorem measurableSet_regular (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {q : Raw × Phase |
      RegularInitial (RandomBilliard.environment ε hε q.1) q.2} := by
  have heq : {q : Raw × Phase |
      RegularInitial (RandomBilliard.environment ε hε q.1) q.2} =
      {q | q.2.1 ∈ (RandomBilliard.environment ε hε q.1).vacant} ∩
        ⋂ N : ℕ, ⋃ n : ℕ,
          ({q : Raw × Phase | (N : ℝ) ≤
              (state (RandomBilliard.environment ε hε q.1) q.2 n).clock} ∪
            {q | (state (RandomBilliard.environment ε hε q.1) q.2 n).status = .free}) := by
    ext q
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_iUnion, mem_union,
      regularInitial_iff_nat_coverage]
  rw [heq]
  exact (BilliardRaw.measurableSet_vacant ε hε).inter
    (MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
      (measurableSet_le measurable_const
        (measurable_coe_nnreal_real.comp (BilliardRaw.measurable_state_clock ε hε n))).union
        (measurableSet_free_state ε hε n))

theorem measurableSet_escape (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {q : Raw × Phase |
      TrueEscape (RandomBilliard.environment ε hε q.1) q.2} := by
  have heq : {q : Raw × Phase |
      TrueEscape (RandomBilliard.environment ε hε q.1) q.2} =
      {q | RegularInitial (RandomBilliard.environment ε hε q.1) q.2} ∩
        ((⋃ n : ℕ, {q : Raw × Phase |
          (state (RandomBilliard.environment ε hε q.1) q.2 n).status = .free}) ∪
          ⋂ R : ℕ, ⋃ n : ℕ, {q : Raw × Phase |
            (R : ℝ) < ‖(state (RandomBilliard.environment ε hε q.1) q.2 n).pose.1‖}) := by
    ext q
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_iUnion, mem_union,
      trueEscape_iff_countable]
  rw [heq]
  exact (measurableSet_regular ε hε).inter
    ((MeasurableSet.iUnion fun n => measurableSet_free_state ε hε n).union
      (MeasurableSet.iInter fun R => MeasurableSet.iUnion fun n =>
        measurableSet_lt measurable_const (BilliardRaw.measurable_state_pose ε hε n).fst.norm))

#print axioms Q32.BilliardRawEvents.measurableSet_regular
#print axioms Q32.BilliardRawEvents.measurableSet_escape

end Q32.BilliardRawEvents
