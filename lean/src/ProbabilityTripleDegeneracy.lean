import FoundationSegmentGeometry
import ProbabilitySegmentIncidence
import ProbabilityPairDegeneracy

/-! Actual segment triple intersections: geometric and compact-witness helpers. -/

noncomputable section

open Set MeasureTheory

namespace Q32.TripleDegeneracy

open Q32.SegmentIncidence

/-- Three marked segments, with left-associated product order. -/
abbrev TripleParam := (Marked × Marked) × Marked

/-- Three centers, with the same left-associated product order. -/
abbrev CenterTriple := (Plane × Plane) × Plane

/-- The actual common-point event for three equal-length mirror segments. -/
def tripleHit (ε : ℝ) (hε : 0 < ε) (p : TripleParam) : Prop :=
  ∃ x : Plane, incident ε hε p.1.1 x ∧ incident ε hε p.1.2 x ∧
    incident ε hε p.2 x

/-- A non-overlapping pair of actual segments has at most one common point. -/
theorem intersection_subsingleton_of_not_overlap (s t : Segment)
    (h : ¬ foundationSegment_Overlap s t) : (s.carrier ∩ t.carrier).Subsingleton := by
  have hc (u : Segment) : Convex ℝ u.carrier := by
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective u.inclination
    rw [u.carrier_of_angle θ hθ, carrierAt]
    exact convex_segment _ _
  intro x hx y hy
  by_contra hxy
  exact h ⟨x, y, hxy, ((hc s).inter (hc t)).segment_subset hx hy⟩

private abbrev Endpoints := Plane × Plane
private abbrev EndpointTriple := (Endpoints × Endpoints) × Endpoints
private abbrev Coeff := Set.Icc (0 : ℝ) 1
private abbrev CoeffTriple := (Coeff × Coeff) × Coeff

private def segmentPoint (p : Endpoints) (t : Coeff) : Plane :=
  (1 - (t : ℝ)) • p.1 + (t : ℝ) • p.2

private theorem continuous_segmentPoint : Continuous (fun p : Endpoints × Coeff => segmentPoint p.1 p.2) := by
  unfold segmentPoint
  fun_prop

private theorem mem_segment_iff_segmentPoint (p : Endpoints) (x : Plane) :
    x ∈ segment ℝ p.1 p.2 ↔ ∃ t : Coeff, segmentPoint p t = x := by
  rw [segment_eq_image ℝ]
  constructor
  · rintro ⟨t, ht, htx⟩
    exact ⟨⟨t, ht⟩, htx⟩
  · rintro ⟨t, htx⟩
    exact ⟨t, t.property, htx⟩

private def endpointTripleHit (p : EndpointTriple) : Prop :=
  ∃ x : Plane, x ∈ segment ℝ p.1.1.1 p.1.1.2 ∧
    x ∈ segment ℝ p.1.2.1 p.1.2.2 ∧ x ∈ segment ℝ p.2.1 p.2.2

/-- The triple-intersection set for three arbitrary closed segments is closed
in their six endpoints: three coefficients range in the compact unit interval. -/
private theorem isClosed_endpointTripleHit : IsClosed {p : EndpointTriple | endpointTripleHit p} := by
  let f₁ : EndpointTriple × CoeffTriple → Plane := fun q => segmentPoint q.1.1.1 q.2.1.1
  let f₂ : EndpointTriple × CoeffTriple → Plane := fun q => segmentPoint q.1.1.2 q.2.1.2
  let f₃ : EndpointTriple × CoeffTriple → Plane := fun q => segmentPoint q.1.2 q.2.2
  have hf₁ : Continuous f₁ := continuous_segmentPoint.comp
    (show Continuous (fun q : EndpointTriple × CoeffTriple => (q.1.1.1, q.2.1.1)) from by fun_prop)
  have hf₂ : Continuous f₂ := continuous_segmentPoint.comp
    (show Continuous (fun q : EndpointTriple × CoeffTriple => (q.1.1.2, q.2.1.2)) from by fun_prop)
  have hf₃ : Continuous f₃ := continuous_segmentPoint.comp
    (show Continuous (fun q : EndpointTriple × CoeffTriple => (q.1.2, q.2.2)) from by fun_prop)
  let A : Set (EndpointTriple × CoeffTriple) := {q | f₁ q = f₂ q ∧ f₁ q = f₃ q}
  have hA : IsClosed A := (isClosed_eq hf₁ hf₂).inter (isClosed_eq hf₁ hf₃)
  haveI : CompactSpace Coeff := isCompact_iff_compactSpace.mp isCompact_Icc
  have hproj : IsClosed (Prod.fst '' A) := isClosedMap_fst_of_compactSpace _ hA
  have heq : Prod.fst '' A = {p : EndpointTriple | endpointTripleHit p} := by
    ext p
    constructor
    · rintro ⟨⟨p', ⟨⟨t₁, t₂⟩, t₃⟩⟩, ht, rfl⟩
      refine ⟨segmentPoint p'.1.1 t₁, ?_, ?_, ?_⟩
      · exact (mem_segment_iff_segmentPoint _ _).2 ⟨t₁, rfl⟩
      · exact (mem_segment_iff_segmentPoint _ _).2 ⟨t₂, ht.1.symm⟩
      · exact (mem_segment_iff_segmentPoint _ _).2 ⟨t₃, ht.2.symm⟩
    · rintro ⟨x, hx₁, hx₂, hx₃⟩
      obtain ⟨t₁, ht₁⟩ := (mem_segment_iff_segmentPoint _ _).1 hx₁
      obtain ⟨t₂, ht₂⟩ := (mem_segment_iff_segmentPoint _ _).1 hx₂
      obtain ⟨t₃, ht₃⟩ := (mem_segment_iff_segmentPoint _ _).1 hx₃
      refine ⟨(p, ((t₁,t₂),t₃)), ?_, rfl⟩
      exact ⟨ht₁.trans ht₂.symm, ht₁.trans ht₃.symm⟩
  rwa [heq] at hproj

/-- Pulling the closed six-endpoint event back along measurable endpoint maps
preserves measurability, even when the angular parameter has no continuous
oriented representative. -/
private theorem measurableSet_triple_segments {α : Type*} [MeasurableSpace α]
    (e₁ e₂ e₃ : α → Endpoints) (h₁ : Measurable e₁) (h₂ : Measurable e₂)
    (h₃ : Measurable e₃) :
    MeasurableSet {p : α | ∃ x : Plane, x ∈ segment ℝ (e₁ p).1 (e₁ p).2 ∧
      x ∈ segment ℝ (e₂ p).1 (e₂ p).2 ∧ x ∈ segment ℝ (e₃ p).1 (e₃ p).2} := by
  have hf : Measurable (fun p => ((e₁ p, e₂ p), e₃ p)) := (h₁.prodMk h₂).prodMk h₃
  exact isClosed_endpointTripleHit.measurableSet.preimage hf

private theorem carrier_segmentAt_eq_segment (ε : ℝ) (hε : 0 < ε) (p : Marked) :
    (segmentAt ε hε p).carrier = segment ℝ (endpointMinus ε p) (endpointPlus ε p) := by
  rw [Segment.carrier_of_angle _ (angleRep p.2) (coe_angleRep p.2)]
  rfl

/-- The true triple-hit event is jointly measurable in all three marked segments.
It is the measurable pullback of a closed event in the six endpoints. -/
theorem measurableSet_tripleHit (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {p : TripleParam | tripleHit ε hε p} := by
  let e : Marked → Endpoints := fun p => (endpointMinus ε p, endpointPlus ε p)
  have he : Measurable e := (measurable_endpointMinus ε).prodMk (measurable_endpointPlus ε)
  have h₁ : Measurable (fun p : TripleParam => e p.1.1) := he.comp measurable_fst.fst
  have h₂ : Measurable (fun p : TripleParam => e p.1.2) := he.comp measurable_fst.snd
  have h₃ : Measurable (fun p : TripleParam => e p.2) := he.comp measurable_snd
  have hm := measurableSet_triple_segments _ _ _ h₁ h₂ h₃
  have heq : {p : TripleParam | tripleHit ε hε p} =
      {p : TripleParam | ∃ x : Plane, x ∈ segment ℝ (e p.1.1).1 (e p.1.1).2 ∧
        x ∈ segment ℝ (e p.1.2).1 (e p.1.2).2 ∧
        x ∈ segment ℝ (e p.2).1 (e p.2).2} := by
    ext p
    simp only [mem_setOf_eq, tripleHit, incident, carrier_segmentAt_eq_segment, e]
  rw [heq]
  exact hm

/-- In a fixed non-overlapping first-pair fiber, choose the common point only
in this fiber. No globally measurable choice of an intersection point is used. -/
private theorem volume_common_fiber_zero (s t : Segment) (third : Plane → Segment)
    (hnot : ¬ foundationSegment_Overlap s t)
    (hzero : ∀ x : Plane, (volume : Measure Plane) {z | x ∈ (third z).carrier} = 0) :
    (volume : Measure Plane) {z | ∃ x, x ∈ s.carrier ∧ x ∈ t.carrier ∧
      x ∈ (third z).carrier} = 0 := by
  classical
  by_cases hne : (s.carrier ∩ t.carrier).Nonempty
  · obtain ⟨x, hx⟩ := hne
    refine measure_mono_null ?_ (hzero x)
    intro z ⟨y, hys, hyt, hyz⟩
    have hyx : y = x := (intersection_subsingleton_of_not_overlap s t hnot) ⟨hys, hyt⟩ hx
    simpa [hyx] using hyz
  · have hempty : {z : Plane | ∃ x, x ∈ s.carrier ∧ x ∈ t.carrier ∧
        x ∈ (third z).carrier} = ∅ := by
      ext z
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨x, hxs, hxt, _⟩
      exact hne ⟨x, hxs, hxt⟩
    rw [hempty, measure_empty]

/-- A measurable triple-intersection event is null once the actual overlap
exception is null and all fixed-point third-segment center fibers are null. This
is an internal Fubini step; concrete facts are supplied by the incidence and
pair-degeneracy modules below. -/
private theorem volume_triple_of_pair_and_fibers
    (s t : (Plane × Plane) → Segment) (third : Plane → Segment)
    (hmeas : MeasurableSet {v : (Plane × Plane) × Plane | ∃ x,
      x ∈ (s v.1).carrier ∧ x ∈ (t v.1).carrier ∧ x ∈ (third v.2).carrier})
    (hpair : ((volume : Measure Plane).prod volume)
      {u | foundationSegment_Overlap (s u) (t u)} = 0)
    (hzero : ∀ x : Plane, (volume : Measure Plane) {z | x ∈ (third z).carrier} = 0) :
    (((volume : Measure Plane).prod volume).prod volume)
      {v : (Plane × Plane) × Plane | ∃ x,
        x ∈ (s v.1).carrier ∧ x ∈ (t v.1).carrier ∧ x ∈ (third v.2).carrier} = 0 := by
  classical
  apply Measure.measure_prod_null_of_ae_null hmeas
  have hae : ∀ᵐ u ∂((volume : Measure Plane).prod volume),
      ¬ foundationSegment_Overlap (s u) (t u) := by
    apply ae_iff.mpr
    simpa only [not_not] using hpair
  filter_upwards [hae] with u hu
  exact volume_common_fiber_zero (s u) (t u) third hu hzero

/-- Restriction to three fixed, possibly equal inclinations. -/
private theorem measurableSet_tripleHit_fixed_angles (ε : ℝ) (hε : 0 < ε)
    (a b c : Inclination) :
    MeasurableSet {v : CenterTriple |
      tripleHit ε hε (((v.1.1, a), (v.1.2, b)), (v.2, c))} := by
  let f : CenterTriple → TripleParam :=
    fun v => (((v.1.1, a), (v.1.2, b)), (v.2, c))
  have hf : Measurable f := by
    exact ((measurable_fst.fst.prodMk measurable_const).prodMk
      (measurable_fst.snd.prodMk measurable_const)).prodMk
      (measurable_snd.prodMk measurable_const)
  exact (measurableSet_tripleHit ε hε).preimage hf

/-- Internal Fubini reduction: the first-pair overlap is the only exceptional
set. The public theorem below will discharge this input using 012. -/
private theorem volume_tripleHit_of_overlap_null (ε : ℝ) (hε : 0 < ε)
    (a b c : Inclination)
    (hpair : ((volume : Measure Plane).prod volume)
      {u : Plane × Plane | foundationSegment_Overlap
        (segmentAt ε hε (u.1, a)) (segmentAt ε hε (u.2, b))} = 0) :
    (((volume : Measure Plane).prod volume).prod volume)
      {v : CenterTriple | tripleHit ε hε (((v.1.1, a), (v.1.2, b)), (v.2, c))} = 0 := by
  apply volume_triple_of_pair_and_fibers
    (fun u => segmentAt ε hε (u.1, a))
    (fun u => segmentAt ε hε (u.2, b))
    (fun z => segmentAt ε hε (z, c))
  · simpa only [tripleHit, incident] using measurableSet_tripleHit_fixed_angles ε hε a b c
  · exact hpair
  · intro x
    exact volume_incident_fixed_angle ε hε c x

/-- For every fixed triple of inclinations, including repetitions and parallel
cases, the three-center set producing a common point has product area zero. -/
theorem volume_tripleHit_fixed_angles (ε : ℝ) (hε : 0 < ε)
    (a b c : Inclination) :
    (((volume : Measure Plane).prod volume).prod volume)
      {v : CenterTriple | tripleHit ε hε (((v.1.1, a), (v.1.2, b)), (v.2, c))} = 0 := by
  apply volume_tripleHit_of_overlap_null ε hε a b c
  exact Q32.PairDegeneracy.volume_overlap_fixed_angles ε hε a b

#print axioms Q32.TripleDegeneracy.intersection_subsingleton_of_not_overlap
#print axioms Q32.TripleDegeneracy.measurableSet_tripleHit
#print axioms Q32.TripleDegeneracy.volume_tripleHit_fixed_angles

end Q32.TripleDegeneracy
