import Q32RadialCutoffSmooth
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : CompactSpace Direction := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

def HasLocalAxisOn (surface : EuclideanConeSurface X sing)
    (u b : RegularPhase surface → ℂ) (ξ : Plane) (D : Set (RegularPart X sing)) : Prop :=
  ∀ e : DirectionChart (RegularPart X sing), ∀ φ : Plane → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ e.val.target →
    tsupport φ ⊆ e.val.symm ⁻¹' D →
    ∀ ψ : Direction → ℂ, Continuous ψ →
      (∫ w : Plane × Direction, (fderiv ℝ φ w.1 (directionVector w.2*ξ)) •
        (ψ w.2 * chartPull surface.regularFlat u e w)
        ∂(((volume : Measure Plane).restrict e.val.target).prod angleHaar)) =
      -(∫ w : Plane × Direction, φ w.1 • (ψ w.2 * chartPull surface.regularFlat b e w)
        ∂(((volume : Measure Plane).restrict e.val.target).prod angleHaar))

theorem q32_localAxisOn_univ_X (surface : EuclideanConeSurface X sing)
    (u b : RegularPhase surface → ℂ) :
    HasLocalAxisOn surface u b 1 univ ↔ HasLocalTransport surface u b := by
  unfold HasLocalAxisOn HasLocalTransport
  simp [mul_one]

theorem q32_localAxisOn_univ_Y (surface : EuclideanConeSurface X sing)
    (u b : RegularPhase surface → ℂ) :
    HasLocalAxisOn surface u b Complex.I univ ↔ HasLocalTransverseTransport surface u b := by
  unfold HasLocalAxisOn HasLocalTransverseTransport
  simp

theorem q32_boundedChartTest_mul_integrable
    (U K : Set Plane) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (F : Plane × Direction → ℂ)
    (hF : MemLp F 2 (((volume : Measure Plane).restrict U).prod angleHaar))
    (a : Plane × Direction → ℂ) (ha : Continuous a)
    (hzero : ∀ z, z.1 ∉ K → a z = 0) :
    Integrable (fun z => a z * F z) (((volume : Measure Plane).restrict U).prod angleHaar) := by
  let ν := ((volume : Measure Plane).restrict U).prod angleHaar
  let S : Set (Plane × Direction) := K ×ˢ univ
  let m := (volume : Measure Plane).restrict K
  have hKS : MeasurableSet K := hK.isClosed.measurableSet
  have hS : MeasurableSet S := hKS.prod MeasurableSet.univ
  have hmeq : ν.restrict S = m.prod angleHaar := by
    change ((((volume : Measure Plane).restrict U).prod angleHaar).restrict (K ×ˢ univ)) = _
    rw [← Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict hKS,inter_eq_left.mpr hKU]
  letI : IsFiniteMeasure m := ⟨by simpa [m,hKS] using hK.measure_lt_top (μ := (volume : Measure Plane))⟩
  have hm : MemLp F 2 (m.prod angleHaar) := by
    rw [← hmeq]
    exact hF.restrict S
  have hs : IsCompact S := hK.prod isCompact_univ
  obtain ⟨C,hC⟩ := (hs.image ha.norm).bddAbove
  have he : ∀ᵐ z ∂m.prod angleHaar, z ∈ S := by
    rw [← hmeq]
    exact ae_restrict_mem hS
  have hi : Integrable (fun z => a z * F z) (m.prod angleHaar) := by
    refine ((hm.integrable (by norm_num)).norm.const_mul C).mono'
      (ha.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
    filter_upwards [he] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC ⟨z,hz,rfl⟩) (norm_nonneg _)
  have hij : IntegrableOn (fun z => a z * F z) S ν := by
    rw [IntegrableOn,hmeq]
    exact hi
  exact hij.integrable_of_forall_notMem_eq_zero fun z hz => by
    rw [hzero z (fun h => hz ⟨h,mem_univ _⟩),zero_mul]

theorem q32_axis_test_integrable
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (e : DirectionChart (RegularPart X sing)) (u b : PhaseL2 surface μ) (ξ : Plane)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ e.val.target) (ψ : Direction → ℂ) (hψ : Continuous ψ) :
    Integrable (fun w => (fderiv ℝ φ w.1 (directionVector w.2 * ξ)) •
      (ψ w.2 * chartPull surface.regularFlat u e w))
      (((volume : Measure Plane).restrict e.val.target).prod angleHaar) ∧
    Integrable (fun w => φ w.1 • (ψ w.2 * chartPull surface.regularFlat b e w))
      (((volume : Measure Plane).restrict e.val.target).prod angleHaar) := by
  have hv : Continuous directionVector := by
    have hfun : directionVector = fun θ : Direction => (θ.cos : ℂ) + (θ.sin : ℂ)*Complex.I := by
      funext θ
      exact Real.Angle.coe_toCircle θ
    rw [hfun]
    exact (Complex.continuous_ofReal.comp Real.Angle.continuous_cos).add
      ((Complex.continuous_ofReal.comp Real.Angle.continuous_sin).mul continuous_const)
  have hd : Continuous (fun w : Plane × Direction =>
      fderiv ℝ φ w.1 (directionVector w.2 * ξ)) :=
    ((hφ.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
      ((hv.comp continuous_snd).mul continuous_const)
  constructor
  · simpa only [smul_mul_assoc] using
      q32_boundedChartTest_mul_integrable e.val.target (tsupport φ) e.val.open_target hφc hφs _
        (chartPull_memLp_two surface μ _ (Lp.memLp u) e)
        (fun w => (fderiv ℝ φ w.1 (directionVector w.2 * ξ)) • ψ w.2)
        (hd.smul (hψ.comp continuous_snd)) (fun z hz => by
          rw [fderiv_of_notMem_tsupport ℝ hz,zero_apply,zero_smul])
  · simpa only [smul_mul_assoc] using
      q32_boundedChartTest_mul_integrable e.val.target (tsupport φ) e.val.open_target hφc hφs _
        (chartPull_memLp_two surface μ _ (Lp.memLp b) e) (fun w => φ w.1 • ψ w.2)
        ((hφ.continuous.comp continuous_fst).smul (hψ.comp continuous_snd)) (fun z hz => by
          rw [image_eq_zero_of_notMem_tsupport hz,zero_smul])

/-- A chart-slice test statement suffices for the genuine phase
distributional equality: integrate over angle with every test ψ. -/
theorem q32_axisOn_of_ae_slice_tests
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (u b : PhaseL2 surface μ) (ξ : Plane) (D : Set (RegularPart X sing))
    (h : ∀ e : DirectionChart (RegularPart X sing), ∀ φ : Plane → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ e.val.target →
      tsupport φ ⊆ e.val.symm ⁻¹' D →
      ∀ᵐ θ ∂angleHaar,
        (∫ y in e.val.target, fderiv ℝ φ y (directionVector θ * ξ) •
          chartPull surface.regularFlat u e (y,θ)) =
        -(∫ y in e.val.target, φ y • chartPull surface.regularFlat b e (y,θ))) :
    HasLocalAxisOn surface u b ξ D := by
  intro e φ hφ hφc hφs hD ψ hψ
  obtain ⟨hl,hr⟩ := q32_axis_test_integrable surface μ e u b ξ φ hφ hφc hφs ψ hψ
  rw [integral_prod_symm _ hl,integral_prod_symm _ hr,← integral_neg]
  apply integral_congr_ae
  filter_upwards [h e φ hφ hφc hφs hD] with θ hθ
  have hm (k : ℝ) (a : ℂ) : k • (ψ θ * a) = ψ θ * (k • a) := by
    simp only [Complex.real_smul]
    ring
  simp_rw [hm,integral_const_mul,hθ,mul_neg]

#print axioms q32_axis_test_integrable
#print axioms q32_axisOn_of_ae_slice_tests
end Q32.FlatSurface.FourierParallel
