import BilliardMeasurable
import ProbabilityPoissonGeneralPosition

noncomputable section
open MeasureTheory
open scoped NNReal Classical

namespace Q32.SModel

/-! The fixed-origin argument below adapts only the single-segment incidence and
single-slot transfer from the read-only `../lean/src/ProbabilitySegmentIncidence.lean`,
`ProbabilityPoissonCells.lean`, `ProbabilityCandidateNullTransfer.lean`, and
`ProbabilityPoissonGeneralPosition.lean`. It does not use the general-position result. -/

namespace OriginVacantAux

open Set MeasureTheory ProbabilityTheory PoissonModel

local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

private def angleRep (a : Inclination) : ℝ :=
  (AddCircle.measurableEquivIco Real.pi 0 a : ℝ)

private theorem coe_angleRep (a : Inclination) : (angleRep a : Inclination) = a :=
  AddCircle.coe_equivIco

private theorem measurable_angleRep : Measurable angleRep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco Real.pi 0).measurable

private def segmentAt (ε : ℝ) (hε : 0 < ε) (p : Marked) : Segment :=
  ⟨p.1, p.2, ε, hε⟩

private def incident (ε : ℝ) (hε : 0 < ε) (p : Marked) (x : Plane) : Prop :=
  x ∈ (segmentAt ε hε p).carrier

private theorem continuous_unitDirection : Continuous unitDirection := by
  unfold unitDirection
  fun_prop

private def parameterMap (c u : Plane) : ℝ →ᵃ[ℝ] Plane :=
  AffineMap.const ℝ ℝ c + (LinearMap.toSpanSingleton ℝ Plane u).toAffineMap

private theorem parameterMap_apply (c u : Plane) (r : ℝ) :
    parameterMap c u r = c + r • u := by
  simp [parameterMap]

private theorem carrierAt_parameter (c : Plane) (ε θ : ℝ) (hε : 0 < ε) :
    carrierAt c ε θ = (fun r : ℝ => c + r • unitDirection θ) '' Icc (-ε / 2) (ε / 2) := by
  let f := parameterMap c (unitDirection θ)
  have hf (r : ℝ) : f r = c + r • unitDirection θ := parameterMap_apply _ _ _
  change carrierAt c ε θ = f '' Icc (-ε / 2) (ε / 2)
  rw [← segment_eq_Icc (by linarith : -ε / 2 ≤ ε / 2), image_segment]
  simp [carrierAt, endpointMinusAt, endpointPlusAt, hf, neg_div, sub_eq_add_neg]

private theorem incident_iff_parameter (ε : ℝ) (hε : 0 < ε) (p : Marked) (x : Plane) :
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

private theorem measurableSet_incident (ε : ℝ) (hε : 0 < ε) (x : Plane) :
    MeasurableSet {p : Marked | incident ε hε p x} := by
  let f : Marked → (Plane × ℝ) × Plane := fun p => ((p.1, angleRep p.2), x)
  have hf : Measurable f :=
    (measurable_fst.prodMk (measurable_angleRep.comp measurable_snd)).prodMk measurable_const
  have heq : {p : Marked | incident ε hε p x} =
      f ⁻¹' {q : (Plane × ℝ) × Plane | ∃ t ∈ Icc (-ε / 2) (ε / 2),
        q.1.1 + t • unitDirection q.1.2 = q.2} := by
    ext p
    exact incident_iff_parameter ε hε p x
  rw [heq]
  exact (closed_real_incidence ε).measurableSet.preimage hf

/-- For each deterministic angle the incident centers lie in a null affine line. -/
private theorem volume_incident_fixed_angle (ε : ℝ) (hε : 0 < ε) (a : Inclination)
    (x : Plane) : (volume : Measure Plane) {c | incident ε hε (c, a) x} = 0 := by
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

private theorem translate_preimage_cell (z : Grid) :
    (fun x : Plane => gridShift z + x) ⁻¹' cell z = unitCell := by
  ext x
  simp only [Set.mem_preimage, cell, unitCell, Set.mem_setOf_eq, gridShift,
    Complex.add_re, Complex.add_im, Int.cast_zero, zero_add]
  constructor <;> intro h <;> rcases h with ⟨h1, h2, h3, h4⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private theorem translated_localLaw (z : Grid) :
    Measure.map (fun x : Local => gridShift z + x.val) localLaw =
      (volume : Measure Plane).restrict (cell z) := by
  have ht : Measurable (fun x : Plane => gridShift z + x) := measurable_const.add measurable_id
  calc
    Measure.map (fun x : Local => gridShift z + x.val) localLaw =
        Measure.map (fun x : Plane => gridShift z + x)
          (Measure.map (Subtype.val : Local → Plane) localLaw) := by
            rw [Measure.map_map ht measurable_subtype_coe]
            rfl
    _ = (volume : Measure Plane).restrict (cell z) := by
      rw [localLaw_map, ← translate_preimage_cell z,
        ← Measure.restrict_map ht (cell_measurable z), map_add_left_eq_self]

private theorem rawLaw_marked_point (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (s : Slot) : Measure.map (fun ω => (point ω s, mark ω s)) (rawLaw μ) =
      ((volume : Measure Plane).restrict (cell s.1)).prod μ := by
  have hm : Measurable (fun x : Local => gridShift s.1 + x.val) :=
    measurable_const.add measurable_subtype_coe
  have hmp : Measurable (Prod.map (fun x : Local => gridShift s.1 + x.val)
      (id : Inclination → Inclination)) := (hm.comp measurable_fst).prodMk measurable_snd
  calc
    Measure.map (fun ω => (point ω s, mark ω s)) (rawLaw μ) =
      Measure.map (Prod.map (fun x : Local => gridShift s.1 + x.val) id)
        (candidateLaw μ) := by
          rw [← rawLaw_candidate μ s, Measure.map_map hmp (measurable_candidate s)]
          rfl
    _ = ((volume : Measure Plane).restrict (cell s.1)).prod μ := by
      rw [candidateLaw, ← Measure.map_prod_map localLaw μ hm measurable_id,
        translated_localLaw, Measure.map_id]

private theorem raw_incident_null (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) (s : Slot) (x : Plane) :
    rawLaw μ {ω | incident ε hε (point ω s, mark ω s) x} = 0 := by
  let E : Set Marked := {p | incident ε hε p x}
  have hE : MeasurableSet E := measurableSet_incident ε hε x
  change rawLaw μ ((fun ω => (point ω s, mark ω s)) ⁻¹' E) = 0
  rw [← Measure.map_apply ((measurable_point s).prodMk (measurable_mark s)) hE,
    rawLaw_marked_point]
  let v : Measure Plane := (volume : Measure Plane).restrict (cell s.1)
  have hp : MeasurePreserving (Prod.swap : Inclination × Plane → Plane × Inclination)
      (μ.prod v) (v.prod μ) := Measure.measurePreserving_swap
  change (v.prod μ) E = 0
  rw [← hp.measure_preimage hE.nullMeasurableSet]
  apply Measure.measure_prod_null_of_ae_null (hE.preimage hp.measurable)
  apply Filter.Eventually.of_forall
  intro a
  exact le_antisymm (le_trans (Measure.restrict_le_self _)
    (le_of_eq (volume_incident_fixed_angle ε hε a x))) bot_le

end OriginVacantAux

/-- General position of the actual active-slot family; no density of μ is assumed. -/
theorem poisson_ae_generalPosition (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂PoissonModel.rawLaw μ,
      GeneralPosition (RandomBilliard.environment ε hε ω) := by
  exact PoissonGeneralPosition.ae_generalPosition μ ε hε

/-- The fixed origin is off every actual mirror, for each fixed positive length. -/
theorem poisson_ae_originVacant (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂PoissonModel.rawLaw μ,
      (0 : Plane) ∈ (RandomBilliard.environment ε hε ω).vacant := by
  have hslot (s : PoissonModel.Slot) : ∀ᵐ ω ∂PoissonModel.rawLaw μ,
      ¬ OriginVacantAux.incident ε hε
        (PoissonModel.point ω s, PoissonModel.mark ω s) 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using OriginVacantAux.raw_incident_null μ ε hε s 0
  filter_upwards [ae_all_iff.mpr hslot] with ω hω
  change (0 : Plane) ∉ (RandomBilliard.environment ε hε ω).mirrors
  intro hmem
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hmem
  exact hω s.val hs

/-- Actual marked Poisson geometric regularity, for arbitrary probability marks. -/
theorem poisson_ae_geometry (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂PoissonModel.rawLaw μ,
      GeneralPosition (RandomBilliard.environment ε hε ω) ∧
        (0 : Plane) ∈ (RandomBilliard.environment ε hε ω).vacant := by
  filter_upwards [poisson_ae_generalPosition μ ε hε, poisson_ae_originVacant μ ε hε]
    with ω hgeneral horigin
  exact ⟨hgeneral, horigin⟩

#print axioms Q32.SModel.poisson_ae_geometry

end Q32.SModel
