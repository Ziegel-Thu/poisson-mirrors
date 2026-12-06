import AnalysisLimitsGrid
import AnalysisLimitsCutoff
import AnalysisLimitsOrbit
import AnalysisLimitsAverageBridge
import AnalysisLimitsAverageDomination
import AnalysisLimitsGoodSet
import AnalysisLimitsSafeSupport
import Q32Mathlib

open MeasureTheory Filter

namespace Q32

/-- The good-orbit cutoff and its actual time average satisfy the grid error,
    domination, common support, and strong-generator endpoint estimates. -/
theorem good_time_average_abstract
    {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (Φ : ℝ → α → α)
    (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (hzero : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t : ℝ, ∀ x, Φ (s + t) x = Φ s (Φ t x))
    (hcont : ∀ b : Lp ℂ 2 μ, Continuous (fun t : ℝ =>
      Lp.compMeasurePreserving (Φ t) (hΦ t) b))
    (r : α → ℝ) (hr : Measurable r)
    (hLip : ∀ z, LipschitzWith 1 (fun t : ℝ => r (Φ t z)))
    (s δ L C : ℝ) (hs : 0 < s) (hδ : 0 < δ) (hC : 0 ≤ C)
    (harea : μ {z | r z ≤ (L + 1) * δ} ≤ ENNReal.ofReal (C * δ ^ 2))
    (f : Lp ℂ 2 μ)
    (hf : ∀ t, Lp.compMeasurePreserving (Φ t) (hΦ t) f = f)
    (H F : ℝ) (hH : 0 ≤ H) (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ H)
    (hF : ‖f‖ ≤ F)
    (S : Set α) (hS : MeasurableSet S)
    (hfS : ∀ᵐ x ∂μ, x ∉ S → f x = 0) :
    let T := s / δ
    let G := goodOrbitSet Φ r T (L * δ)
    let hG : MeasurableSet G := measurableSet_goodOrbitSet Φ r T (L * δ)
      (fun t => hr.comp (hΦ t).measurable) (fun z => (hLip z).continuous)
    let a := cutoffL2 μ G hG f
    let g := timeAverageL2 μ Φ hΦ T a
    let b := Lp.compMeasurePreserving (Φ (-T)) (hΦ (-T)) a
    let U := koopmanL2Equiv μ Φ hΦ hzero hadd
    let K := S ∩ {x | L * δ < r x}
    0 < T ∧
      μ Gᶜ ≤ ENNReal.ofReal (2 * C * (s + δ ^ 2)) ∧
      ‖a‖ ≤ F ∧ ‖g‖ ≤ F ∧
      ‖g - f‖ ≤ H * Real.sqrt (2 * C * (s + δ ^ 2)) ∧
      (∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖) ∧
      a ∈ supportedL2 μ K ∧
      b ∈ supportedL2 μ K ∧
      g ∈ supportedL2 μ K ∧
      ∃ hdom : g ∈ strongGeneratorDom U,
        strongGenerator U ⟨g, hdom⟩ = T⁻¹ • (a - b) ∧
        ‖strongGenerator U ⟨g, hdom⟩‖ ≤ 2 * F / T ∧
        ‖strongGenerator U ⟨g, hdom⟩‖ ≤ 2 * F * δ / s ∧
        strongGenerator U ⟨g, hdom⟩ ∈ supportedL2 μ K := by
  dsimp only
  let T := s / δ
  let G := goodOrbitSet Φ r T (L * δ)
  let hG : MeasurableSet G := measurableSet_goodOrbitSet Φ r T (L * δ)
    (fun t => hr.comp (hΦ t).measurable) (fun z => (hLip z).continuous)
  let a := cutoffL2 μ G hG f
  let g := timeAverageL2 μ Φ hΦ T a
  let b := Lp.compMeasurePreserving (Φ (-T)) (hΦ (-T)) a
  let U := koopmanL2Equiv μ Φ hΦ hzero hadd
  let K := S ∩ {x | L * δ < r x}
  change 0 < T ∧
    μ Gᶜ ≤ ENNReal.ofReal (2 * C * (s + δ ^ 2)) ∧
    ‖a‖ ≤ F ∧ ‖g‖ ≤ F ∧
    ‖g - f‖ ≤ H * Real.sqrt (2 * C * (s + δ ^ 2)) ∧
    (∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖) ∧
    a ∈ supportedL2 μ K ∧ b ∈ supportedL2 μ K ∧ g ∈ supportedL2 μ K ∧
    ∃ hdom : g ∈ strongGeneratorDom U,
      strongGenerator U ⟨g, hdom⟩ = T⁻¹ • (a - b) ∧
      ‖strongGenerator U ⟨g, hdom⟩‖ ≤ 2 * F / T ∧
      ‖strongGenerator U ⟨g, hdom⟩‖ ≤ 2 * F * δ / s ∧
      strongGenerator U ⟨g, hdom⟩ ∈ supportedL2 μ K
  have hT : 0 < T := div_pos hs hδ
  have hTδ : T * δ = s := by
    dsimp [T]
    field_simp
  have hGc : Gᶜ = {z | ∃ t ∈ Set.Icc 0 T, r (Φ t z) ≤ L * δ} := by
    ext z
    simp [G, goodOrbitSet, not_forall, not_lt, and_assoc]
  have hbad : μ Gᶜ ≤ ENNReal.ofReal (2 * C * (s + δ ^ 2)) := by
    rw [hGc]
    simpa only [hTδ] using
      (analysisLimitsGrid_bad_segment_measure μ Φ hΦ r hr hLip T δ L C
        hT.le hδ hC harea)
  have haF : ‖a‖ ≤ F := cutoffL2_norm_le_of_norm_le μ G hG f F hF
  have hgF : ‖g‖ ≤ F :=
    (timeAverageL2_norm_le_of_continuous μ Φ hΦ T hT a (hcont a)).trans haF
  have herr : ‖g - f‖ ≤ H * Real.sqrt (2 * C * (s + δ ^ 2)) :=
    (timeAverageL2_sub_invariant_le_of_continuous μ Φ hΦ T hT a f (hcont a) hf).trans
      (cutoffL2_sub_norm_le_of_measure_le μ G hG f H hH hbound
        (2 * C * (s + δ ^ 2)) (by positivity) hbad)
  have hgdom : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖ :=
    timeAverageL2_cutoff_norm_ae_le μ Φ hΦ hcont G hG f hf T hT
  have hacut : ∀ᵐ x ∂μ, ‖a x‖ ≤ ‖f x‖ := by
    filter_upwards [cutoffL2_coeFn μ G hG f] with x hx
    change a x = _ at hx
    rw [hx]
    by_cases hxG : x ∈ G <;> simp [hxG]
  have hbdom : ∀ᵐ x ∂μ, ‖b x‖ ≤ ‖f x‖ := by
    have hinv := Lp.coeFn_compMeasurePreserving f (hΦ (-T))
    rw [hf (-T)] at hinv
    filter_upwards [Lp.coeFn_compMeasurePreserving a (hΦ (-T)), hinv,
      (hΦ (-T)).quasiMeasurePreserving.tendsto_ae hacut] with x hba hfx hcut
    change ‖a (Φ (-T) x)‖ ≤ ‖f (Φ (-T) x)‖ at hcut
    simpa only [b, Function.comp_apply, hba, hfx] using hcut
  have haK : a ∈ supportedL2 μ K := by
    change ∀ᵐ x ∂μ, x ∉ K → a x = 0
    filter_upwards [cutoffL2_coeFn μ G hG f, hfS] with x hcut hfx hxK
    change a x = _ at hcut
    by_cases hxG : x ∈ G
    · have hxSafe : L * δ < r x := by
        have hz := hxG 0 ⟨le_rfl, hT.le⟩
        simpa only [hzero] using hz
      have hxS : x ∉ S := fun hxS => hxK ⟨hxS, hxSafe⟩
      rw [hcut, Set.indicator_of_mem hxG]
      exact hfx hxS
    · rw [hcut, Set.indicator_of_notMem hxG]
  have hbK : b ∈ supportedL2 μ K := by
    change ∀ᵐ x ∂μ, x ∉ K → b x = 0
    have hcut := (hΦ (-T)).quasiMeasurePreserving.tendsto_ae
      (cutoffL2_coeFn μ G hG f)
    filter_upwards [Lp.coeFn_compMeasurePreserving a (hΦ (-T)), hcut, hbdom, hfS]
      with x hcomp hcutx hbx hfx hxK
    by_cases hxS : x ∈ S
    · have hxunsafe : ¬ L * δ < r x := fun hsafe => hxK ⟨hxS, hsafe⟩
      have hxnot : Φ (-T) x ∉ G := by
        intro hxG
        exact hxunsafe (goodOrbitSet_preimage_neg_subset Φ r hzero hadd T (L * δ) T
          ⟨hT.le, le_rfl⟩ hxG)
      change a (Φ (-T) x) = _ at hcutx
      change b x = _ at hcomp
      simp only [Function.comp_apply] at hcomp
      rw [hcomp, hcutx, Set.indicator_of_notMem hxnot]
    · have hbzero : ‖b x‖ ≤ 0 := by simpa [hfx hxS] using hbx
      exact norm_le_zero_iff.mp hbzero
  have hgK : g ∈ supportedL2 μ K := by
    change ∀ᵐ x ∂μ, x ∉ K → g x = 0
    have hgS := timeAverageL2_cutoff_eq_zero_off μ Φ hΦ hcont G hG f hf T hT S hS hfS
    have hgsafe := timeAverageL2_goodOrbitSet_supported μ Φ hΦ hzero hadd hcont
      r hr (fun z => (hLip z).continuous) T (L * δ) f
    filter_upwards [hgS, hgsafe] with x hxs hsafe hxK
    by_cases hxS : x ∈ S
    · apply hsafe
      exact le_of_not_gt (fun hx => hxK ⟨hxS, hx⟩)
    · exact hxs hxS
  have hdom : g ∈ strongGeneratorDom U :=
    timeAverageL2_mem_generatorDom μ Φ hΦ hzero hadd hcont T hT a
  have hformula : strongGenerator U ⟨g, hdom⟩ = T⁻¹ • (a - b) :=
    strongGenerator_timeAverageL2 μ Φ hΦ hzero hadd hcont T hT a hdom
  have hgen : ‖strongGenerator U ⟨g, hdom⟩‖ ≤ 2 * F / T :=
    strongGenerator_timeAverageL2_norm_le_of_norm_le μ Φ hΦ hzero hadd hcont T hT a hdom F haF
  have hgen' : ‖strongGenerator U ⟨g, hdom⟩‖ ≤ 2 * F * δ / s := by
    convert hgen using 1
    dsimp [T]
    field_simp
  have hgenK : strongGenerator U ⟨g, hdom⟩ ∈ supportedL2 μ K := by
    rw [hformula]
    exact ((supportedL2 μ K).restrictScalars ℝ).smul_mem T⁻¹
      ((supportedL2 μ K).sub_mem haK hbK)
  exact ⟨hT, hbad, haF, hgF, herr, hgdom, haK, hbK, hgK,
    hdom, hformula, hgen, hgen', hgenK⟩

/-- The independent infinite-radius case has the full cutoff, and its average
    equals the input when the input is invariant and the time is positive. -/
theorem good_time_average_top
    {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (Φ : ℝ → α → α)
    (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (f : Lp ℂ 2 μ)
    (hf : ∀ t, Lp.compMeasurePreserving (Φ t) (hΦ t) f = f)
    (T : ℝ) (hT : 0 < T) (c : ℝ) :
    goodOrbitSetTop Φ (fun _ => ⊤) T c = Set.univ ∧
      cutoffL2 μ Set.univ MeasurableSet.univ f = f ∧
      timeAverageL2 μ Φ hΦ T (cutoffL2 μ Set.univ MeasurableSet.univ f) = f := by
  have hcut : cutoffL2 μ Set.univ MeasurableSet.univ f = f := by
    apply Lp.ext
    filter_upwards [cutoffL2_coeFn μ Set.univ MeasurableSet.univ f] with x hx
    simpa using hx
  have hint : IntegrableOn (fun t : ℝ =>
      Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) f) (Set.Icc 0 T) := by
    have heq : (fun t : ℝ => Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) f) =
        (fun _ : ℝ => f) := funext (fun t => hf (-t))
    rw [heq]
    exact integrable_const f
  have havg : timeAverageL2 μ Φ hΦ T f = f := by
    have h := timeAverageL2_sub_invariant_le μ Φ hΦ T hT f f hint hf
    have hz : ‖timeAverageL2 μ Φ hΦ T f - f‖ ≤ 0 := by simpa using h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)
  exact ⟨goodOrbitSetTop_const_top Φ T c, hcut, by rw [hcut, havg]⟩

#print axioms good_time_average_abstract
#print axioms good_time_average_top

end Q32
