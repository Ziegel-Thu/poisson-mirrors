import BilliardMeasurable
import ProbabilityPairDegeneracy
import ProbabilityTripleDegeneracy
import ProbabilityCandidateNullTransfer

/-! General position and origin avoidance for the actual active-slot environment.
All countable encodings use fixed slots, not a measurable structure on environments. -/

noncomputable section

open Set MeasureTheory
open Q32.PoissonModel Q32.SegmentIncidence
open Q32.PairDegeneracy Q32.TripleDegeneracy

namespace Q32.PoissonGeneralPosition

/-- Reuse the unique marked-point observation of the candidate-transfer module. -/
abbrev slotMarked := Q32.CandidateNullTransfer.markedPoint

theorem measurable_slotMarked (s : Slot) : Measurable (fun ω => slotMarked ω s) :=
  Q32.CandidateNullTransfer.measurable_markedPoint s

@[simp] theorem segmentAt_slotMarked (ω : Raw) (ε : ℝ) (hε : 0 < ε)
    (s : ActiveSlot ω) :
    segmentAt ε hε (slotMarked ω s.val) = PoissonModel.segment ε hε ω s := rfl

/-- Distinct active slots whose two actual segments violate a pair condition. -/
def pairEvent (ε : ℝ) (hε : 0 < ε) (s t : Slot) : Set Raw :=
  {ω | s ≠ t ∧ active ω s ∧ active ω t ∧ pairBad ε hε (slotMarked ω s) (slotMarked ω t)}

/-- Three pairwise distinct active slots whose segments meet in one point. -/
def tripleEvent (ε : ℝ) (hε : 0 < ε) (s t u : Slot) : Set Raw :=
  {ω | s ≠ t ∧ s ≠ u ∧ t ≠ u ∧ active ω s ∧ active ω t ∧ active ω u ∧
    tripleHit ε hε ((slotMarked ω s, slotMarked ω t), slotMarked ω u)}

/-- An active slot whose actual segment contains the origin. -/
def originEvent (ε : ℝ) (hε : 0 < ε) (s : Slot) : Set Raw :=
  {ω | active ω s ∧ incident ε hε (slotMarked ω s) 0}

theorem measurableSet_pairEvent (ε : ℝ) (hε : 0 < ε) (s t : Slot) :
    MeasurableSet (pairEvent ε hε s t) := by
  by_cases h : s = t
  · simp [pairEvent, h]
  · have hm : MeasurableSet {ω : Raw | pairBad ε hε (slotMarked ω s) (slotMarked ω t)} :=
      (measurableSet_pairBad ε hε).preimage ((measurable_slotMarked s).prodMk (measurable_slotMarked t))
    have heq : pairEvent ε hε s t = {ω : Raw | active ω s ∧ active ω t ∧
        pairBad ε hε (slotMarked ω s) (slotMarked ω t)} := by
      ext ω
      simp [pairEvent, h]
    rw [heq]
    exact (measurableSet_active s).inter ((measurableSet_active t).inter hm)

theorem measurableSet_tripleEvent (ε : ℝ) (hε : 0 < ε) (s t u : Slot) :
    MeasurableSet (tripleEvent ε hε s t u) := by
  by_cases hst : s = t
  · simp [tripleEvent, hst]
  by_cases hsu : s = u
  · simp [tripleEvent, hsu]
  by_cases htu : t = u
  · simp [tripleEvent, htu]
  · have hm : MeasurableSet {ω : Raw |
        tripleHit ε hε ((slotMarked ω s, slotMarked ω t), slotMarked ω u)} :=
      (measurableSet_tripleHit ε hε).preimage
        (((measurable_slotMarked s).prodMk (measurable_slotMarked t)).prodMk (measurable_slotMarked u))
    have heq : tripleEvent ε hε s t u = {ω : Raw | active ω s ∧ active ω t ∧ active ω u ∧
        tripleHit ε hε ((slotMarked ω s, slotMarked ω t), slotMarked ω u)} := by
      ext ω
      simp [tripleEvent, hst, hsu, htu]
    rw [heq]
    exact (measurableSet_active s).inter ((measurableSet_active t).inter ((measurableSet_active u).inter hm))

theorem measurableSet_originEvent (ε : ℝ) (hε : 0 < ε) (s : Slot) :
    MeasurableSet (originEvent ε hε s) := by
  exact (measurableSet_active s).inter
    ((measurableSet_incident ε hε 0).preimage (measurable_slotMarked s))

/-- Countable fixed-slot encoding of every active pair defect. -/
def pairBadSet (ε : ℝ) (hε : 0 < ε) : Set Raw :=
  ⋃ s : Slot, ⋃ t : Slot, pairEvent ε hε s t

/-- Countable fixed-slot encoding of every active triple intersection. -/
def tripleBadSet (ε : ℝ) (hε : 0 < ε) : Set Raw :=
  ⋃ s : Slot, ⋃ t : Slot, ⋃ u : Slot, tripleEvent ε hε s t u

/-- Countable fixed-slot encoding of origin-on-active-segment. -/
def originBadSet (ε : ℝ) (hε : 0 < ε) : Set Raw :=
  ⋃ s : Slot, originEvent ε hε s

theorem measurableSet_pairBadSet (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet (pairBadSet ε hε) :=
  MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun t => measurableSet_pairEvent ε hε s t

theorem measurableSet_tripleBadSet (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet (tripleBadSet ε hε) :=
  MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun t =>
    MeasurableSet.iUnion fun u => measurableSet_tripleEvent ε hε s t u

theorem measurableSet_originBadSet (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet (originBadSet ε hε) :=
  MeasurableSet.iUnion fun s => measurableSet_originEvent ε hε s

/-- Pair and triple predicates on the fixed, sample-independent slot type. -/
def slotGeneralPosition (ω : Raw) (ε : ℝ) (hε : 0 < ε) : Prop :=
  ω ∉ pairBadSet ε hε ∧ ω ∉ tripleBadSet ε hε

theorem slotGeneralPosition_iff (ω : Raw) (ε : ℝ) (hε : 0 < ε) :
    slotGeneralPosition ω ε hε ↔
      (∀ s t : Slot, s ≠ t → active ω s → active ω t →
        ¬ pairBad ε hε (slotMarked ω s) (slotMarked ω t)) ∧
      (∀ s t u : Slot, s ≠ t → s ≠ u → t ≠ u →
        active ω s → active ω t → active ω u →
        ¬ tripleHit ε hε ((slotMarked ω s, slotMarked ω t), slotMarked ω u)) := by
  simp only [slotGeneralPosition, pairBadSet, tripleBadSet, mem_iUnion, pairEvent,
    tripleEvent, mem_setOf_eq, not_exists, not_and]

theorem paperGeneralPosition_iff_slotGeneralPosition (ω : Raw) (ε : ℝ) (hε : 0 < ε) :
    foundationSegment_PaperGeneralPosition (environment ε hε ω) ↔
      slotGeneralPosition ω ε hε := by
  rw [slotGeneralPosition_iff]
  constructor
  · rintro ⟨hoverlap, hend, htriple⟩
    constructor
    · intro s t hst hs ht hbad
      let i : ActiveSlot ω := ⟨s, hs⟩
      let j : ActiveSlot ω := ⟨t, ht⟩
      have hij : i ≠ j := fun h => hst (congrArg Subtype.val h)
      rcases hbad with h | h | h
      · apply Set.disjoint_left.mp (hend i j hij)
        exact h.choose_spec.1
        exact h.choose_spec.2
      · apply Set.disjoint_left.mp (hend j i hij.symm)
        exact h.choose_spec.1
        exact h.choose_spec.2
      · exact hoverlap i j hij h
    · intro s t u hst hsu htu hs ht hu hhit
      let i : ActiveSlot ω := ⟨s, hs⟩
      let j : ActiveSlot ω := ⟨t, ht⟩
      let k : ActiveSlot ω := ⟨u, hu⟩
      have hij : i ≠ j := fun h => hst (congrArg Subtype.val h)
      have hik : i ≠ k := fun h => hsu (congrArg Subtype.val h)
      have hjk : j ≠ k := fun h => htu (congrArg Subtype.val h)
      obtain ⟨x, hx⟩ := hhit
      exact htriple i j k hij hik hjk x hx
  · rintro ⟨hpair, htrip⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hoverlap
      apply hpair i.val j.val (fun h => hij (Subtype.ext h)) i.property j.property
      exact Or.inr (Or.inr hoverlap)
    · intro i j hij
      apply Set.disjoint_left.mpr
      intro x hxi hxj
      apply hpair i.val j.val (fun h => hij (Subtype.ext h)) i.property j.property
      exact Or.inl ⟨x, hxi, hxj⟩
    · intro i j k hij hik hjk x hx
      apply htrip i.val j.val k.val (fun h => hij (Subtype.ext h))
        (fun h => hik (Subtype.ext h)) (fun h => hjk (Subtype.ext h))
        i.property j.property k.property
      exact ⟨x, hx⟩

theorem origin_off_iff_not_mem_originBadSet (ω : Raw) (ε : ℝ) (hε : 0 < ε) :
    (0 : Plane) ∉ (environment ε hε ω).mirrors ↔ ω ∉ originBadSet ε hε := by
  simp only [MirrorEnvironment.mirrors, mem_iUnion, originBadSet, originEvent,
    mem_setOf_eq, not_exists, not_and]
  constructor
  · intro h s hs
    exact h ⟨s, hs⟩
  · intro h s
    exact h s.val s.property

theorem measurableSet_paperGeneralPosition (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {ω : Raw | foundationSegment_PaperGeneralPosition (environment ε hε ω)} := by
  have heq : {ω : Raw | foundationSegment_PaperGeneralPosition (environment ε hε ω)} =
      (pairBadSet ε hε ∪ tripleBadSet ε hε)ᶜ := by
    ext ω
    simp only [mem_setOf_eq, mem_compl_iff, mem_union, not_or]
    exact paperGeneralPosition_iff_slotGeneralPosition ω ε hε
  rw [heq]
  exact ((measurableSet_pairBadSet ε hε).union (measurableSet_tripleBadSet ε hε)).compl

theorem measurableSet_generalPosition (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {ω : Raw | GeneralPosition (environment ε hε ω)} := by
  convert measurableSet_paperGeneralPosition ε hε using 1
  ext ω
  exact foundationSegment_generalPosition_iff_paper _

theorem measurableSet_origin_off_mirrors (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {ω : Raw | (0 : Plane) ∉ (environment ε hε ω).mirrors} := by
  have heq : {ω : Raw | (0 : Plane) ∉ (environment ε hε ω).mirrors} =
      (originBadSet ε hε)ᶜ := by
    ext ω
    exact origin_off_iff_not_mem_originBadSet ω ε hε
  rw [heq]
  exact (measurableSet_originBadSet ε hε).compl

/-- Countable aggregation needs no independence from the activity indicators. -/
theorem pairBadSet_null_of_fixed (ν : Measure Raw) (ε : ℝ) (hε : 0 < ε)
    (hpair : ∀ s t : Slot, s ≠ t →
      ν {ω | pairBad ε hε (slotMarked ω s) (slotMarked ω t)} = 0) :
    ν (pairBadSet ε hε) = 0 := by
  apply measure_iUnion_null
  intro s
  apply measure_iUnion_null
  intro t
  by_cases hst : s = t
  · subst t
    simp [pairEvent]
  · exact measure_mono_null (fun _ h => h.2.2.2) (hpair s t hst)

theorem tripleBadSet_null_of_fixed (ν : Measure Raw) (ε : ℝ) (hε : 0 < ε)
    (htriple : ∀ s t u : Slot, s ≠ t → s ≠ u → t ≠ u →
      ν {ω | tripleHit ε hε ((slotMarked ω s, slotMarked ω t), slotMarked ω u)} = 0) :
    ν (tripleBadSet ε hε) = 0 := by
  apply measure_iUnion_null
  intro s
  apply measure_iUnion_null
  intro t
  apply measure_iUnion_null
  intro u
  by_cases hst : s = t
  · subst t
    simp [tripleEvent]
  by_cases hsu : s = u
  · subst u
    simp [tripleEvent]
  by_cases htu : t = u
  · subst u
    simp [tripleEvent]
  · exact measure_mono_null (fun _ h => h.2.2.2.2.2.2) (htriple s t u hst hsu htu)

theorem originBadSet_null_of_fixed (ν : Measure Raw) (ε : ℝ) (hε : 0 < ε)
    (hincident : ∀ s : Slot, ν {ω | incident ε hε (slotMarked ω s) 0} = 0) :
    ν (originBadSet ε hε) = 0 := by
  apply measure_iUnion_null
  intro s
  exact measure_mono_null (fun _ h => h.2) (hincident s)

/-- Purely logical assembly of separately proved fixed-slot null bounds. -/
theorem ae_paper_of_fixed_null (ν : Measure Raw) (ε : ℝ) (hε : 0 < ε)
    (hpair : ∀ s t : Slot, s ≠ t →
      ν {ω | pairBad ε hε (slotMarked ω s) (slotMarked ω t)} = 0)
    (htriple : ∀ s t u : Slot, s ≠ t → s ≠ u → t ≠ u →
      ν {ω | tripleHit ε hε ((slotMarked ω s, slotMarked ω t), slotMarked ω u)} = 0) :
    ∀ᵐ ω ∂ν, foundationSegment_PaperGeneralPosition (environment ε hε ω) := by
  have hp : ∀ᵐ ω ∂ν, ω ∉ pairBadSet ε hε := by
    apply ae_iff.mpr
    simpa only [not_not, setOf_mem_eq] using pairBadSet_null_of_fixed ν ε hε hpair
  have ht : ∀ᵐ ω ∂ν, ω ∉ tripleBadSet ε hε := by
    apply ae_iff.mpr
    simpa only [not_not, setOf_mem_eq] using tripleBadSet_null_of_fixed ν ε hε htriple
  filter_upwards [hp, ht] with ω hωp hωt
  exact (paperGeneralPosition_iff_slotGeneralPosition ω ε hε).mpr ⟨hωp, hωt⟩

theorem ae_origin_off_of_fixed_null (ν : Measure Raw) (ε : ℝ) (hε : 0 < ε)
    (hincident : ∀ s : Slot, ν {ω | incident ε hε (slotMarked ω s) 0} = 0) :
    ∀ᵐ ω ∂ν, (0 : Plane) ∉ (environment ε hε ω).mirrors := by
  have ho : ∀ᵐ ω ∂ν, ω ∉ originBadSet ε hε := by
    apply ae_iff.mpr
    simpa only [not_not, setOf_mem_eq] using originBadSet_null_of_fixed ν ε hε hincident
  filter_upwards [ho] with ω hω
  exact (origin_off_iff_not_mem_originBadSet ω ε hε).mpr hω

/-- The active-pair bad set is null under the actual raw Poisson-cell law. -/
theorem pairBadSet_null (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) : rawLaw μ (pairBadSet ε hε) = 0 :=
  pairBadSet_null_of_fixed (rawLaw μ) ε hε
    (Q32.CandidateNullTransfer.raw_pairBad_null μ ε hε)

/-- The active-triple bad set is null under the actual raw Poisson-cell law. -/
theorem tripleBadSet_null (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) : rawLaw μ (tripleBadSet ε hε) = 0 :=
  tripleBadSet_null_of_fixed (rawLaw μ) ε hε
    (Q32.CandidateNullTransfer.raw_tripleHit_null μ ε hε)

/-- The active origin-incidence set is null under the actual raw law. -/
theorem originBadSet_null (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) : rawLaw μ (originBadSet ε hε) = 0 :=
  originBadSet_null_of_fixed (rawLaw μ) ε hε
    (fun s => Q32.CandidateNullTransfer.raw_incident_null μ ε hε s 0)

/-- For each fixed positive length, the actual environment satisfies the
paper's general-position conditions almost surely, for any probability mark law. -/
theorem ae_paperGeneralPosition (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂rawLaw μ, foundationSegment_PaperGeneralPosition (environment ε hε ω) :=
  ae_paper_of_fixed_null (rawLaw μ) ε hε
    (Q32.CandidateNullTransfer.raw_pairBad_null μ ε hε)
    (Q32.CandidateNullTransfer.raw_tripleHit_null μ ε hε)

/-- The equivalent foundation general-position structure holds a.s. for each
fixed positive length. No claim of a common full-measure set for all lengths is made. -/
theorem ae_generalPosition (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂rawLaw μ, GeneralPosition (environment ε hε ω) := by
  filter_upwards [ae_paperGeneralPosition μ ε hε] with ω hω
  exact (foundationSegment_generalPosition_iff_paper _).mpr hω

/-- The origin lies outside all actual active mirrors, a.s. for each fixed
positive length, even when the inclination law has atoms. -/
theorem origin_off_mirrors (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂rawLaw μ, (0 : Plane) ∉ (environment ε hε ω).mirrors :=
  ae_origin_off_of_fixed_null (rawLaw μ) ε hε
    (fun s => Q32.CandidateNullTransfer.raw_incident_null μ ε hε s 0)

end Q32.PoissonGeneralPosition

#print axioms Q32.PoissonGeneralPosition.measurableSet_pairEvent
#print axioms Q32.PoissonGeneralPosition.measurableSet_tripleEvent
#print axioms Q32.PoissonGeneralPosition.measurableSet_originEvent
#print axioms Q32.PoissonGeneralPosition.paperGeneralPosition_iff_slotGeneralPosition
#print axioms Q32.PoissonGeneralPosition.origin_off_iff_not_mem_originBadSet
#print axioms Q32.PoissonGeneralPosition.measurableSet_paperGeneralPosition
#print axioms Q32.PoissonGeneralPosition.measurableSet_generalPosition
#print axioms Q32.PoissonGeneralPosition.measurableSet_origin_off_mirrors
#print axioms Q32.PoissonGeneralPosition.ae_paper_of_fixed_null
#print axioms Q32.PoissonGeneralPosition.ae_origin_off_of_fixed_null
#print axioms Q32.PoissonGeneralPosition.pairBadSet_null
#print axioms Q32.PoissonGeneralPosition.tripleBadSet_null
#print axioms Q32.PoissonGeneralPosition.originBadSet_null
#print axioms Q32.PoissonGeneralPosition.ae_paperGeneralPosition
#print axioms Q32.PoissonGeneralPosition.ae_generalPosition
#print axioms Q32.PoissonGeneralPosition.origin_off_mirrors
