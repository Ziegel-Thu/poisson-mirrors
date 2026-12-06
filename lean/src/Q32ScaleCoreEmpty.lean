import Q32ScaleCoreNonempty

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_kernel_graph_of_cover (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (hδ : 0 < δ) (a b : PhaseL2 surface μ)
    (hcover : Q32SafeSmoothingCover surface μ δ a)
    (hb : HasDerivAt (fun t : ℝ => koopman surface μ F t a) b 0)
    (k : Plane → ℝ) (hk : Integrable k volume) (hku : ∀ z, 1 < ‖z‖ → k z = 0) :
    HasDerivAt (fun t : ℝ => koopman surface μ F t
      (positionKernelAverage surface μ F k (-δ) a))
      (positionKernelAverage surface μ F k (-δ) b) 0 := by
  obtain ⟨R,hR,ha,hcov⟩ := hcover
  let D := phaseProj surface ⁻¹' R
  let S := phaseProj surface ⁻¹' Metric.cthickening (2*δ) R
  apply positionKernelAverage_hasDerivAt_of_eventual_commutation surface μ F k hk (-δ) a b hb
  have ht : ∀ᶠ t : ℝ in 𝓝 0, |t| < δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
  filter_upwards [ht] with t ht
  have hr : |t| + |-δ| < 4*δ := by rw [abs_neg,abs_of_pos hδ]; linarith
  refine positionKernel_koopman_commute_supported surface μ F S D t (-δ) (4*δ) hr k hk hku
    (fun q hq => hcov (directionProj surface.regularFlat q) hq) a ha ?_
  intro z hz q hq
  let s := (-δ)*‖z‖
  have hs : |s| ≤ δ := by
    rw [show |s| = δ * ‖z‖ by simp [s,abs_mul,abs_of_pos hδ,abs_of_nonneg (norm_nonneg _)]]
    exact mul_le_of_le_one_right hδ.le hz
  let u := positionShiftMap surface μ F s z.arg (F.map t q)
  let v := F.map t (positionShiftMap surface μ F s z.arg q)
  have hu : dist (phaseProj surface u) (phaseProj surface q) ≤ 2*δ := by
    have h1 := positionShiftMap_base_dist_le surface μ F s z.arg (F.map t q)
    have h2 := (regularFlow_phaseProj_lipschitz surface μ F q).dist_le_mul t 0
    simp only [F.zero,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero] at h2
    exact (dist_triangle _ (phaseProj surface (F.map t q)) _).trans (by linarith)
  have hv : dist (phaseProj surface v) (phaseProj surface q) ≤ 2*δ := by
    have h1 := positionShiftMap_base_dist_le surface μ F s z.arg q
    have h2 := (regularFlow_phaseProj_lipschitz surface μ F (positionShiftMap surface μ F s z.arg q)).dist_le_mul t 0
    simp only [F.zero,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero] at h2
    exact (dist_triangle _ (phaseProj surface (positionShiftMap surface μ F s z.arg q)) _).trans
      (by linarith)
  have hnot (w : RegularPhase surface) (hd : dist (phaseProj surface w) (phaseProj surface q) ≤ 2*δ) :
      w ∉ D := by
    intro hw
    exact hq (Metric.mem_cthickening_of_dist_le _ _ _ R hw (by rwa [dist_comm]))
  exact ⟨hnot u hu,hnot v hv⟩

private theorem q32_compact_cover_empty (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (hsing : ¬ sing.Nonempty) (K : Set X) (hK : IsCompact K) :
    ∃ ε > (0:ℝ), ∀ δ, 0 < δ → δ < ε → ∀ a : PhaseL2 surface μ,
      (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → a z = 0) → Q32SafeSmoothingCover surface μ δ a := by
  letI : ProperSpace X := surface.proper
  obtain ⟨r,hr,hKr⟩ := hK.exists_isCompact_cthickening
  let R : Set (RegularPart X sing) := Subtype.val ⁻¹' Metric.cthickening r K
  have hsur : Function.Surjective (Subtype.val : RegularPart X sing → X) := by
    intro x
    exact ⟨⟨x,fun hx => hsing ⟨x,hx⟩⟩,rfl⟩
  have hR : IsCompact R :=
    Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
      rw [show Subtype.val '' R = Metric.cthickening r K from
        Set.image_preimage_eq_of_subset (by rw [hsur.range_eq]; exact subset_univ _)]
      exact hKr)
  have hcover : R ⊆ ⋃ e : DirectionChart (RegularPart X sing), e.val.source := fun p _ =>
    mem_iUnion.mpr ⟨⟨chartAt Plane p,chart_mem_atlas _ _⟩,mem_chart_source _ _⟩
  obtain ⟨ε,hε,hcov⟩ := lebesgue_number_lemma_of_metric hR (fun e => e.val.open_source) hcover
  refine ⟨min (r/2) (ε/4),lt_min (by positivity) (by positivity),?_⟩
  intro δ hδ hεd a ha
  refine ⟨K,hK,ha,?_⟩
  intro p hp
  have hp' : p ∈ R :=
    Metric.cthickening_mono (by linarith [hεd.trans_le (min_le_left _ _)]) _ hp
  obtain ⟨e,he⟩ := hcov p hp'
  refine ⟨⟨e.val,fun f => orientedFlatAtlas_transition_locallyRigid surface.regularFlat e.property f.property⟩,?_⟩
  intro q hq
  exact he (Metric.ball_subset_ball (by linarith [hεd.trans_le (min_le_right _ _)]) hq)

theorem q32_prepareScaleCore_empty (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (hsing : ¬ sing.Nonempty) (a E : PhaseL2 surface μ) (K : Set X) (H : ℝ) :
    Q32PrepareScaleCoreLeaf surface μ F a E K H := by
  intro hK hH hinv hsup hh htail
  obtain ⟨u,hu⟩ := htail
  obtain ⟨ε,hε,hcov⟩ := q32_compact_cover_empty surface μ hsing K hK
  have hinva (t : ℝ) : koopman surface μ F t a = a := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving a (F.preserving t),hinv t] with z h1 h2
    exact h1.trans h2
  have hga : HasDerivAt (fun t : ℝ => koopman surface μ F t a) 0 0 := by
    simp_rw [hinva]
    exact hasDerivAt_const _ _
  let δ (n : ℕ) := (ε/2) / ((n:ℝ)+1)
  have hδpos (n) : 0 < δ n := by dsimp [δ]; positivity
  have hδsmall (n) : δ n < ε :=
    (div_le_self (half_pos hε).le (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_lt (half_lt_self hε)
  have hδz : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,mul_zero,mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1:ℝ) / ((n:ℝ)+1))
        atTop (𝓝 0)).const_mul (ε/2)
  have hsafe (n) := hcov _ (hδpos n) (hδsmall n) a hsup
  have hzero (k : Plane → ℝ) (d : ℝ) : positionKernelAverage surface μ F k d (0 : PhaseL2 surface μ) = 0 := by
    simp [positionKernelAverage]
  refine ⟨0,le_rfl,fun s hs => ⟨{
    δ := δ, raw := fun _ => a, speed := fun _ => 0
    δpos := hδpos, δzero := hδz, raw_bdd := fun _ => le_rfl
    raw_close := by simp, raw_support := fun _ => hsup, raw_height := fun _ => hh, safe := hsafe
    smooth_compare := q32_smoothed_weak_comparison surface μ F δ hδz _ ‖a‖ (fun _ => le_rfl)
    smooth_graph := ?_, speed_zero := tendsto_const_nhds, energy_product := by simp
    pair_zero := ?_ }⟩⟩
  · intro n
    have h := q32_kernel_graph_of_cover surface μ F _ (hδpos n) a 0 (hsafe n) hga
      planeKernel planeKernel_integrable planeKernel_unitSupport
    simpa only [positionSmoothing,hzero] using h
  · have hpair (n : ℕ) : firstLinearPairing surface μ E (q32TransverseSmooth surface μ F (δ n) a) = 0 := by
      let k := positionDerivativeWeight Complex.I
      let g := positionKernelAverage surface μ F k (-(δ n)) a
      have h := q32_kernel_graph_of_cover surface μ F _ (hδpos n) a 0 (hsafe n) hga k
        (positionDerivativeWeight_integrable _) (positionDerivativeWeight_vanishes_outside_unit _)
      rw [hzero] at h
      have hz := firstLimit_generator_skew surface μ F u g E 0 hu h
      simp only [firstLinearPairing,inner_zero_left,neg_zero] at hz
      simpa only [q32TransverseSmooth,firstLinearPairing,inner_smul_left_eq_smul,show k = _ from rfl] using
        (show inner ℂ ((δ n)⁻¹ • g) E = 0 by rw [inner_smul_left_eq_smul,hz,smul_zero])
    simp only [hpair]
    exact tendsto_const_nhds

theorem q32_prepareScaleCore (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (a E : PhaseL2 surface μ) (K : Set X) (H : ℝ) :
    Q32PrepareScaleCoreLeaf surface μ F a E K H := by
  by_cases h : sing.Nonempty
  · exact q32_prepareScaleCore_nonempty surface μ F h a E K H
  · exact q32_prepareScaleCore_empty surface μ F h a E K H

#print axioms q32_kernel_graph_of_cover
#print axioms q32_prepareScaleCore_empty
#print axioms q32_prepareScaleCore
end Q32.FlatSurface.FourierParallel
