import Q32AuxSmoothingSlices

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_aux_weak_test_of_smooth_slices
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (c : AuxFlatChart (RegularPart X sing)) (W : Set Plane) (hW : IsOpen W)
    (hWt : W ⊆ c.val.target) (ξ : Plane)
    (u b : PhaseL2 surface μ)
    (hs : ∀ᵐ θ ∂angleHaar, ∃ g : Plane → ℂ, ContDiff ℝ 1 g ∧
      (∀ᵐ x ∂(volume : Measure Plane).restrict W,
        auxChartPull surface.regularFlat u c (x,θ) = g x ∧
        auxChartPull surface.regularFlat b c (x,θ) = fderiv ℝ g x (directionVector θ*ξ)))
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ W) (ψ : Direction → ℂ) (hψ : Continuous ψ) :
    q32AuxAxisTest surface.regularFlat u b ξ c φ ψ := by
  obtain ⟨hL,hR⟩ := q32_aux_axis_test_integrable surface μ c u b ξ φ hφ hφc
    (hφs.trans hWt) ψ hψ
  unfold q32AuxAxisTest
  rw [integral_prod_symm _ hL,integral_prod_symm _ hR,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hs] with θ th
  obtain ⟨g,hg,he⟩ := th
  let v := directionVector θ*ξ
  let L (x : Plane) := fderiv ℝ φ x v • auxChartPull surface.regularFlat u c (x,θ)
  let R (x : Plane) := φ x • auxChartPull surface.regularFlat b c (x,θ)
  let L' (x : Plane) := fderiv ℝ φ x v • g x
  let R' (x : Plane) := φ x • fderiv ℝ g x v
  have hmul (r : ℝ) (z : ℂ) : r • (ψ θ * z) = ψ θ * (r • z) := by
    simp only [Complex.real_smul]; ring
  simp_rw [hmul,integral_const_mul]
  have hI : (∫ x in c.val.target, L x) = -(∫ x in c.val.target, R x) := by
    have hzL : ∀ x ∉ W, L x = 0 := fun x hx => by
      simp [L,fderiv_of_notMem_tsupport ℝ (fun h => hx (hφs h))]
    have hzR : ∀ x ∉ W, R x = 0 := fun x hx => by
      simp [R,image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h))]
    have hzL' : ∀ x ∉ W, L' x = 0 := fun x hx => by
      simp [L',fderiv_of_notMem_tsupport ℝ (fun h => hx (hφs h))]
    have hzR' : ∀ x ∉ W, R' x = 0 := fun x hx => by
      simp [R',image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h))]
    have hsubL := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := (volume : Measure Plane)) c.val.open_target.measurableSet
      hWt (fun x hx => hzL x hx.2)
    have hsubR := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := (volume : Measure Plane)) c.val.open_target.measurableSet
      hWt (fun x hx => hzR x hx.2)
    rw [hsubL,hsubR]
    have hconL : L =ᵐ[(volume : Measure Plane).restrict W] L' := he.mono (fun _ h => congrArg (_ • ·) h.1)
    have hconR : R =ᵐ[(volume : Measure Plane).restrict W] R' := he.mono (fun _ h => congrArg (_ • ·) h.2)
    rw [integral_congr_ae hconL,integral_congr_ae hconR,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzL',setIntegral_eq_integral_of_forall_compl_eq_zero hzR']
    exact (Q32.hasPlaneWeakDeriv_of_contDiff v g hg).2.2 φ hφ hφc
  simpa only [L,R,v,mul_neg] using congrArg (ψ θ * ·) hI

theorem q32_aux_smoothed_weak_axis_tests
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ)
    (c : AuxFlatChart (RegularPart X sing)) (p : RegularPart X sing) (δ : ℝ) (hδ : 0 < δ)
    (hsource : Metric.ball p (4*δ) ⊆ c.val.source)
    (htarget : Metric.ball (c.val p) (4*δ) ⊆ c.val.target)
    (a : PhaseL2 surface μ) (ha : HasLocalTransport surface a 0)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ q32AuxInnerPatch c p δ) (ψ : Direction → ℂ) (hψ : Continuous ψ) :
    q32AuxAxisTest surface.regularFlat (positionSmoothing surface μ F δ a) 0 1 c φ ψ ∧
    q32AuxAxisTest surface.regularFlat (positionSmoothing surface μ F δ a)
      (q32TransverseSmooth surface μ F δ a) Complex.I c φ ψ := by
  let W := q32AuxInnerPatch c p δ
  have hW := q32_auxInnerPatch_open c p δ
  have hWt : W ⊆ c.val.target := fun _ h => h.1.1
  have h := q32_aux_smoothed_pair_slice surface μ F c p δ hδ hsource htarget a ha
  constructor
  · let Z : PhaseL2 surface μ := 0
    have hz := q32_auxChartPull_ae_congr surface μ c (Lp.coeFn_zero ℂ 2 μ.liouville)
    let ν := (volume : Measure Plane).restrict W
    have hz' := ae_mono
      (Measure.prod_mono (Measure.restrict_mono hWt le_rfl) le_rfl :
        ν.prod angleHaar ≤ ((volume : Measure Plane).restrict c.val.target).prod angleHaar) hz
    have hzθ := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae hz')
    have hh : q32AuxAxisTest surface.regularFlat (positionSmoothing surface μ F δ a) Z 1 c φ ψ := by
      refine q32_aux_weak_test_of_smooth_slices surface μ c W hW hWt 1 _ Z ?_ φ hφ hφc hφs ψ hψ
      filter_upwards [h,hzθ] with θ hs hz0
      refine ⟨planeSmooth δ (fun x => auxChartPull surface.regularFlat a c (x,θ)),
        hs.1.of_le (by simp),?_⟩
      filter_upwards [hs.2.2,hz0,ae_restrict_mem (μ := (volume : Measure Plane)) hW.measurableSet]
        with x hx hzero hxW
      refine ⟨hx.1,?_⟩
      change auxChartPull surface.regularFlat Z c (x,θ) =
        auxChartPull surface.regularFlat (0 : RegularPhase surface → ℂ) c (x,θ) at hzero
      rw [mul_one,hs.2.1 x hxW,hzero]
      by_cases ht : x ∈ c.val.target <;> simp [auxChartPull,ht]
    unfold q32AuxAxisTest at hh ⊢
    rw [hh]
    congr 1
    apply integral_congr_ae
    filter_upwards [hz] with z hZ
    rw [hZ]
  · refine q32_aux_weak_test_of_smooth_slices surface μ c W hW hWt Complex.I _ _ ?_
      φ hφ hφc hφs ψ hψ
    filter_upwards [h] with θ hs
    exact ⟨planeSmooth δ (fun x => auxChartPull surface.regularFlat a c (x,θ)),
      hs.1.of_le (by simp),hs.2.2⟩

#print axioms q32_aux_weak_test_of_smooth_slices
#print axioms q32_aux_smoothed_weak_axis_tests
end Q32.FlatSurface.FourierParallel
