import PoissonModel
import ProbabilitySegmentIncidence

/-! # Incidence observations of the actual marked configuration

The parameter region is the genuine carrier incidence event.  The fixed-point
Giry evaluation uses no discreteness or local-finiteness assumption on a measure.
-/

noncomputable section

set_option maxHeartbeats 1200000

open Set MeasureTheory
open scoped ENNReal BigOperators Classical
open Q32.PoissonModel

namespace Q32.ConfigurationEventIncidence

abbrev Config := Measure PoissonModel.Marked

/-- Marked mirrors whose actual carrier contains `x`. -/
def incidenceSet (ε : ℝ) (hε : 0 < ε) (x : Q32.Plane) : Set Marked :=
  {p | Q32.SegmentIncidence.incident ε hε p x}

/-- Mass of mirrors incident at `x`; defined for every Giry configuration. -/
def incidenceMass (ε : ℝ) (hε : 0 < ε) (ξ : Config) (x : Q32.Plane) : ℝ≥0∞ :=
  ξ (incidenceSet ε hε x)

/-- Pointwise positive incidence, not a claim of closedness for arbitrary measures. -/
def onMirror (ε : ℝ) (hε : 0 < ε) (ξ : Config) (x : Q32.Plane) : Prop :=
  incidenceMass ε hε ξ x ≠ 0

/-- The fixed-point parameter set is Borel. -/
theorem measurableSet_incidenceSet (ε : ℝ) (hε : 0 < ε) (x : Q32.Plane) :
    MeasurableSet (incidenceSet ε hε x) :=
  Q32.SegmentIncidence.measurableSet_incident ε hε x

/-- The jointly indexed incidence relation is Borel. -/
theorem measurableSet_incidenceSet_joint (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {q : Marked × Q32.Plane | q.1 ∈ incidenceSet ε hε q.2} :=
  Q32.SegmentIncidence.measurableSet_incident_joint ε hε

/-- Fixed-point evaluation is measurable on all measures in the Giry space. -/
theorem measurable_incidenceMass (ε : ℝ) (hε : 0 < ε) (x : Q32.Plane) :
    Measurable (fun ξ : Config => incidenceMass ε hε ξ x) :=
  Measure.measurable_coe (measurableSet_incidenceSet ε hε x)

/-- Fixed-point nonzero incidence is a measurable Giry event. -/
theorem measurableSet_onMirror (ε : ℝ) (hε : 0 < ε) (x : Q32.Plane) :
    MeasurableSet {ξ : Config | onMirror ε hε ξ x} := by
  exact ((measurableSet_singleton (0 : ℝ≥0∞)).preimage
    (measurable_incidenceMass ε hε x)).compl

/-- Evaluation of the actual counting measure vanishes exactly when no active
slot has its marked point in the measurable set. -/
theorem counting_eq_zero_iff (ω : Raw) (B : Set Marked) (hB : MeasurableSet B) :
    counting ω B = 0 ↔ ∀ s : Slot, active ω s → (point ω s, mark ω s) ∉ B := by
  classical
  rw [counting, Measure.sum_apply _ hB, ENNReal.tsum_eq_zero]
  constructor
  · intro h s ha
    by_contra hb
    have hs := h s
    simp [ha, hb, Measure.dirac_apply' _ hB, Set.indicator] at hs
  · intro h s
    by_cases ha : active ω s
    · have hb := h s ha
      simp [ha, hb, Measure.dirac_apply' _ hB, Set.indicator]
    · simp [ha]

/-- The nonzero form of the counting-measure zero criterion. -/
theorem counting_ne_zero_iff (ω : Raw) (B : Set Marked) (hB : MeasurableSet B) :
    counting ω B ≠ 0 ↔ ∃ s : Slot, active ω s ∧ (point ω s, mark ω s) ∈ B := by
  rw [ne_eq, counting_eq_zero_iff ω B hB]
  simp

/-- The nonzero incidence count is exactly membership of the actual environment's
union of mirror carriers. -/
theorem counting_incidence_ne_zero_iff (ω : Raw) (ε : ℝ) (hε : 0 < ε)
    (x : Q32.Plane) :
    counting ω (incidenceSet ε hε x) ≠ 0 ↔
      x ∈ (Q32.PoissonModel.environment ε hε ω).mirrors := by
  rw [counting_ne_zero_iff _ _ (measurableSet_incidenceSet ε hε x)]
  simp only [Q32.MirrorEnvironment.mirrors, Set.mem_iUnion, incidenceSet, Set.mem_setOf_eq,
    Q32.SegmentIncidence.incident, Q32.SegmentIncidence.segmentAt,
    Q32.PoissonModel.environment, Q32.PoissonModel.segment]
  constructor
  · rintro ⟨s, hs, hx⟩
    exact ⟨⟨s, hs⟩, hx⟩
  · rintro ⟨⟨s, hs⟩, hx⟩
    exact ⟨s, hs, hx⟩

/-- On actual counting configurations the observation is exactly the genuine
mirror union, point by point. -/
theorem onMirror_counting_iff (ω : Raw) (ε : ℝ) (hε : 0 < ε)
    (x : Q32.Plane) :
    onMirror ε hε (counting ω) x ↔
      x ∈ (Q32.PoissonModel.environment ε hε ω).mirrors :=
  counting_incidence_ne_zero_iff ω ε hε x

/-- Evaluation at a moving point is the count of incident active slots. -/
theorem incidenceMass_counting_eq_tsum (ε : ℝ) (hε : 0 < ε)
    (ω : Raw) (x : Q32.Plane) :
    incidenceMass ε hε (counting ω) x = ∑' s : Slot,
      if active ω s ∧ Q32.SegmentIncidence.incident ε hε (point ω s, mark ω s) x
      then (1 : ℝ≥0∞) else 0 := by
  have hB : MeasurableSet (incidenceSet ε hε x) :=
    Q32.SegmentIncidence.measurableSet_incident ε hε x
  rw [incidenceMass, counting, Measure.sum_apply _ hB]
  apply tsum_congr
  intro s
  by_cases ha : active ω s <;>
    by_cases hi : Q32.SegmentIncidence.incident ε hε (point ω s, mark ω s) x <;>
    simp [ha, hi, Measure.dirac_apply' _ (Q32.SegmentIncidence.measurableSet_incident ε hε x),
      incidenceSet, Set.indicator]

/-- Joint measurability is established for the actual Raw counting measures by
summing the measurable active-slot incidence indicators. -/
theorem measurable_incidenceMass_counting_joint (ε : ℝ) (hε : 0 < ε) :
    Measurable (fun q : Raw × Q32.Plane => incidenceMass ε hε (counting q.1) q.2) := by
  have hm : Measurable (fun q : Raw × Q32.Plane => ∑' s : Slot,
      if active q.1 s ∧ Q32.SegmentIncidence.incident ε hε (point q.1 s, mark q.1 s) q.2
      then (1 : ℝ≥0∞) else 0) := by
    apply Measurable.tsum
    intro s
    let f : Raw × Q32.Plane → Q32.SegmentIncidence.Marked × Q32.Plane :=
      fun q => ((point q.1 s, mark q.1 s), q.2)
    have hf : Measurable f := by
      exact (((measurable_point s).comp measurable_fst).prodMk
        ((measurable_mark s).comp measurable_fst)).prodMk measurable_snd
    have hinc : MeasurableSet {q : Raw × Q32.Plane |
        Q32.SegmentIncidence.incident ε hε (point q.1 s, mark q.1 s) q.2} :=
      (Q32.SegmentIncidence.measurableSet_incident_joint ε hε).preimage hf
    exact Measurable.ite (((measurableSet_active s).preimage measurable_fst).inter hinc)
      measurable_const measurable_const
  convert hm using 1
  funext q
  exact incidenceMass_counting_eq_tsum ε hε q.1 q.2

/-- The actual Raw model's nonzero observation is jointly measurable. -/
theorem measurableSet_onMirror_counting_joint (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {q : Raw × Q32.Plane | onMirror ε hε (counting q.1) q.2} := by
  exact (measurableSet_eq_fun (measurable_incidenceMass_counting_joint ε hε)
    measurable_const).compl

/-- Membership of the actual environment's mirror union is jointly measurable. -/
theorem measurableSet_environment_mirrors_joint (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {q : Raw × Q32.Plane |
      q.2 ∈ (Q32.PoissonModel.environment ε hε q.1).mirrors} := by
  convert measurableSet_onMirror_counting_joint ε hε using 1
  ext q
  exact (onMirror_counting_iff q.1 ε hε q.2).symm

#print axioms incidenceSet
#print axioms incidenceMass
#print axioms onMirror
#print axioms measurableSet_incidenceSet
#print axioms measurableSet_incidenceSet_joint
#print axioms measurable_incidenceMass
#print axioms measurableSet_onMirror
#print axioms counting_eq_zero_iff
#print axioms counting_ne_zero_iff
#print axioms counting_incidence_ne_zero_iff
#print axioms onMirror_counting_iff
#print axioms incidenceMass_counting_eq_tsum
#print axioms measurable_incidenceMass_counting_joint
#print axioms measurableSet_onMirror_counting_joint
#print axioms measurableSet_environment_mirrors_joint

end Q32.ConfigurationEventIncidence
