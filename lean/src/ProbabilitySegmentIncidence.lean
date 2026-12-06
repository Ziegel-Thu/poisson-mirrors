import Defs

/-! Incidence of genuine mirror segments, with a measurable unoriented angle
representative and fixed-angle Lebesgue nullity. -/

noncomputable section

open Set MeasureTheory

namespace Q32.SegmentIncidence

abbrev Marked := Q32.Plane × Q32.Inclination

local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

/-- A Borel (not globally continuous) representative in `[0, π)`. -/
def angleRep (a : Inclination) : ℝ :=
  (AddCircle.measurableEquivIco Real.pi 0 a : ℝ)

@[simp] theorem coe_angleRep (a : Inclination) : (angleRep a : Inclination) = a := by
  exact AddCircle.coe_equivIco

theorem measurable_angleRep : Measurable angleRep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco Real.pi 0).measurable

def segmentAt (ε : ℝ) (hε : 0 < ε) (p : Marked) : Q32.Segment :=
  ⟨p.1, p.2, ε, hε⟩

def incident (ε : ℝ) (hε : 0 < ε) (p : Marked) (x : Q32.Plane) : Prop :=
  x ∈ (segmentAt ε hε p).carrier

def endpointMinus (ε : ℝ) (p : Marked) : Plane :=
  endpointMinusAt p.1 ε (angleRep p.2)

def endpointPlus (ε : ℝ) (p : Marked) : Plane :=
  endpointPlusAt p.1 ε (angleRep p.2)

theorem continuous_unitDirection : Continuous unitDirection := by
  unfold unitDirection
  fun_prop

theorem measurable_unitDirection : Measurable unitDirection := continuous_unitDirection.measurable

theorem measurable_endpointMinus (ε : ℝ) : Measurable (endpointMinus ε) := by
  unfold endpointMinus endpointMinusAt
  exact measurable_fst.sub ((measurable_unitDirection.comp
    (measurable_angleRep.comp measurable_snd)).const_smul (ε / 2))

theorem measurable_endpointPlus (ε : ℝ) : Measurable (endpointPlus ε) := by
  unfold endpointPlus endpointPlusAt
  exact measurable_fst.add ((measurable_unitDirection.comp
    (measurable_angleRep.comp measurable_snd)).const_smul (ε / 2))

theorem endpoints_segmentAt (ε : ℝ) (hε : 0 < ε) (p : Marked) :
    (segmentAt ε hε p).endpoints = {endpointMinus ε p, endpointPlus ε p} := by
  rw [Segment.endpoints_of_angle _ (angleRep p.2) (coe_angleRep p.2)]
  rfl

private def parameterMap (c u : Plane) : ℝ →ᵃ[ℝ] Plane :=
  AffineMap.const ℝ ℝ c + (LinearMap.toSpanSingleton ℝ Plane u).toAffineMap

private theorem parameterMap_apply (c u : Plane) (r : ℝ) :
    parameterMap c u r = c + r • u := by
  simp [parameterMap]

/-- The actual closed carrier with a real-angle parameter. -/
theorem carrierAt_parameter (c : Plane) (ε θ : ℝ) (hε : 0 < ε) :
    carrierAt c ε θ = (fun r : ℝ => c + r • unitDirection θ) '' Icc (-ε / 2) (ε / 2) := by
  let f := parameterMap c (unitDirection θ)
  have hf (r : ℝ) : f r = c + r • unitDirection θ := parameterMap_apply _ _ _
  change carrierAt c ε θ = f '' Icc (-ε / 2) (ε / 2)
  rw [← segment_eq_Icc (by linarith : -ε / 2 ≤ ε / 2), image_segment]
  simp [carrierAt, endpointMinusAt, endpointPlusAt, hf, neg_div, sub_eq_add_neg]

theorem incident_iff_parameter (ε : ℝ) (hε : 0 < ε) (p : Marked) (x : Plane) :
    incident ε hε p x ↔ ∃ t ∈ Icc (-ε / 2) (ε / 2),
      p.1 + t • unitDirection (angleRep p.2) = x := by
  unfold incident
  rw [Segment.carrier_of_angle _ (angleRep p.2) (coe_angleRep p.2)]
  change x ∈ carrierAt p.1 ε (angleRep p.2) ↔ _
  rw [carrierAt_parameter _ _ _ hε]
  rfl

private theorem closed_real_incidence (ε : ℝ) :
    IsClosed {q : (Plane × ℝ) × Plane | ∃ t ∈ Icc (-ε / 2) (ε / 2),
      q.1.1 + t • unitDirection q.1.2 = q.2} := by
  let K := {t : ℝ // t ∈ Icc (-ε / 2) (ε / 2)}
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let S : Set (((Plane × ℝ) × Plane) × K) :=
    {q | q.1.1.1 + (q.2 : ℝ) • unitDirection q.1.1.2 = q.1.2}
  have hS : IsClosed S := by
    apply isClosed_eq
    · exact continuous_fst.fst.fst.add
        (continuous_subtype_val.comp continuous_snd |>.smul
          (continuous_unitDirection.comp continuous_fst.fst.snd))
    · exact continuous_fst.snd
  have hproj := isClosedMap_fst_of_compactSpace S hS
  convert hproj using 1
  ext q
  simp only [mem_setOf_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right, S, K,
    Subtype.exists]
  constructor
  · rintro ⟨t, ht, heq⟩; exact ⟨t, ht, heq⟩
  · rintro ⟨t, ht, heq⟩; exact ⟨t, ht, heq⟩

/-- Joint event, including both the parameter and the point. -/
theorem measurableSet_incident_joint (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {q : Marked × Plane | incident ε hε q.1 q.2} := by
  let f : Marked × Plane → (Plane × ℝ) × Plane :=
    fun q => ((q.1.1, angleRep q.1.2), q.2)
  have hf : Measurable f :=
    (measurable_fst.fst.prodMk (measurable_angleRep.comp measurable_fst.snd)).prodMk measurable_snd
  have heq : {q : Marked × Plane | incident ε hε q.1 q.2} =
      f ⁻¹' {q : (Plane × ℝ) × Plane | ∃ t ∈ Icc (-ε / 2) (ε / 2),
        q.1.1 + t • unitDirection q.1.2 = q.2} := by
    ext q
    exact incident_iff_parameter ε hε q.1 q.2
  rw [heq]
  exact (closed_real_incidence ε).measurableSet.preimage hf

theorem measurableSet_incident (ε : ℝ) (hε : 0 < ε) (x : Plane) :
    MeasurableSet {p : Marked | incident ε hε p x} := by
  exact (measurableSet_incident_joint ε hε).preimage (measurable_id.prodMk measurable_const)

/-- Every fixed inclination and fixed point gives a Lebesgue-null set of centers. -/
theorem volume_incident_fixed_angle (ε : ℝ) (hε : 0 < ε) (a : Inclination) (x : Plane) :
    (volume : Measure Plane) {c | incident ε hε (c, a) x} = 0 := by
  let u := unitDirection (angleRep a)
  let U : Submodule ℝ Plane := ℝ ∙ u
  have hu : u ≠ 0 := by
    intro h
    have hn := norm_unitDirection (angleRep a)
    change ‖u‖ = 1 at hn
    simp [h] at hn
  have hU : U ≠ ⊤ := by
    intro htop
    have hdim : Module.finrank ℝ (ℝ ∙ u : Submodule ℝ Plane) = 1 := finrank_span_singleton hu
    change Module.finrank ℝ U = 1 at hdim
    rw [htop, finrank_top, Complex.finrank_real_complex] at hdim
    norm_num at hdim
  have hnull : (volume : Measure Plane) {c | c - x ∈ (U : Set Plane)} = 0 := by
    change (volume : Measure Plane) ((fun c : Plane => c + -x) ⁻¹' (U : Set Plane)) = 0
    rw [measure_preimage_add_right, Measure.addHaar_submodule volume U hU]
  apply measure_mono_null _ hnull
  intro c hc
  obtain ⟨t, ht, heq⟩ := (incident_iff_parameter ε hε (c, a) x).mp hc
  change c - x ∈ U
  apply Submodule.mem_span_singleton.mpr
  refine ⟨-t, ?_⟩
  change (-t) • unitDirection (angleRep a) = c - x
  rw [neg_smul, ← heq]
  abel

#print axioms Q32.SegmentIncidence.coe_angleRep
#print axioms Q32.SegmentIncidence.measurable_angleRep
#print axioms Q32.SegmentIncidence.measurable_endpointMinus
#print axioms Q32.SegmentIncidence.measurable_endpointPlus
#print axioms Q32.SegmentIncidence.endpoints_segmentAt
#print axioms Q32.SegmentIncidence.carrierAt_parameter
#print axioms Q32.SegmentIncidence.incident_iff_parameter
#print axioms Q32.SegmentIncidence.measurableSet_incident_joint
#print axioms Q32.SegmentIncidence.measurableSet_incident
#print axioms Q32.SegmentIncidence.volume_incident_fixed_angle

end Q32.SegmentIncidence
