import Q32LocalAxisDistribution

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal Manifold ContDiff
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

private theorem q32_chart_test_times_smooth
    (surface : EuclideanConeSurface X sing) (e : DirectionChart (RegularPart X sing))
    (χ : RegularPart X sing → ℝ) (hχ : ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ χ)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ e.val.target) :
    ContDiff ℝ ∞ (fun z => φ z * χ (e.val.symm z)) ∧
      HasCompactSupport (fun z => φ z * χ (e.val.symm z)) ∧
      tsupport (fun z => φ z * χ (e.val.symm z)) ⊆ tsupport φ := by
  have hs : tsupport (fun z => φ z * χ (e.val.symm z)) ⊆ tsupport φ := by
    apply closure_mono
    intro z hz
    exact fun hn => hz (by simp [show φ z = 0 from hn])
  refine ⟨?_,hφc.of_isClosed_subset (isClosed_tsupport _) hs,hs⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ e.val.target
  · exact hφ.contDiffAt.mul ((q32_chartCoordinate_smooth surface.regularFlat e χ hχ z hz).contDiffAt
      (e.val.open_target.mem_nhds hz))
  · have hh : z ∈ (tsupport φ)ᶜ := fun hm => hz (hφs hm)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hh] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

/-- A genuine weak product rule on the actual direction bundle. Only a
restricted equation for the uncut field is required. The cutoff may have
noncompact support, provided the multiplied test is in its safe region. -/
theorem q32_axis_cutoff_product
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (u b w jχ cχ : PhaseL2 surface μ) (ξ : Plane) (D : Set (RegularPart X sing))
    (χ : RegularPart X sing → ℝ) (hχ : ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ χ)
    (hu : HasLocalAxisOn surface u b ξ D)
    (hTest : ∀ e : DirectionChart (RegularPart X sing), ∀ φ : Plane → ℝ,
      tsupport φ ⊆ e.val.target →
      tsupport (fun z => φ z * χ (e.val.symm z)) ⊆ e.val.symm ⁻¹' D)
    (hW : ∀ᵐ q ∂μ.liouville, w q = χ (directionProj surface.regularFlat q) • u q)
    (hJ : ∀ᵐ q ∂μ.liouville,
      jχ q = q32_phaseCutoffJet surface.regularFlat χ hχ ξ q • u q)
    (hC : ∀ᵐ q ∂μ.liouville, cχ q = χ (directionProj surface.regularFlat q) • b q) :
    HasLocalAxisOn surface w (jχ+cχ : PhaseL2 surface μ) ξ univ := by
  intro e φ hφ hφc hφs _ ψ hψ
  let χe (z : Plane) := χ (e.val.symm z)
  let Φ (z : Plane) := φ z * χe z
  obtain ⟨hΦ,hΦc,hΦs⟩ := q32_chart_test_times_smooth surface e χ hχ φ hφ hφc hφs
  have hU := hu e Φ hΦ hΦc (hΦs.trans hφs) (hTest e φ hφs) ψ hψ
  let ν := ((volume : Measure Plane).restrict e.val.target).prod angleHaar
  let d (z : Plane × Direction) := directionVector z.2 * ξ
  let A (z : Plane × Direction) := (fderiv ℝ φ z.1 (d z)) •
    (ψ z.2 * chartPull surface.regularFlat w e z)
  let J (z : Plane × Direction) := φ z.1 • (ψ z.2 * chartPull surface.regularFlat jχ e z)
  let C (z : Plane × Direction) := φ z.1 • (ψ z.2 * chartPull surface.regularFlat cχ e z)
  have iA : Integrable A ν := (q32_axis_test_integrable surface μ e w jχ ξ φ hφ hφc hφs ψ hψ).1
  have iJ : Integrable J ν := (q32_axis_test_integrable surface μ e w jχ ξ φ hφ hφc hφs ψ hψ).2
  have iC : Integrable C ν := (q32_axis_test_integrable surface μ e w cχ ξ φ hφ hφc hφs ψ hψ).2
  have hAdd := Lp.coeFn_add jχ cχ
  have htar : ∀ᵐ z : Plane × Direction ∂ν, z.1 ∈ e.val.target :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem e.val.open_target.measurableSet)
  have hL : (fun z : Plane × Direction => fderiv ℝ Φ z.1 (d z) •
      (ψ z.2 * chartPull surface.regularFlat u e z)) =ᵐ[ν] fun z => A z + J z := by
    filter_upwards [q32_chartPull_ae_congr surface μ e hW,q32_chartPull_ae_congr surface μ e hJ,htar]
      with z hWz hJz hz
    let q := directionMk surface.regularFlat e (e.val.symm z.1) (e.val.map_target hz) z.2
    have hWq : w q = χe z.1 • u q := by
      simpa only [chartPull,hz,dif_pos,directionProj_mk] using hWz
    have hJq : jχ q = (fderiv ℝ χe z.1 (d z)) • u q := by
      simpa only [chartPull,hz,dif_pos,q32_phaseCutoffJet_chart,e.val.right_inv hz] using hJz
    dsimp only [q] at hWq hJq
    have hdc : DifferentiableAt ℝ χe z.1 :=
      ((q32_chartCoordinate_smooth surface.regularFlat e χ hχ z.1 hz).contDiffAt
        (e.val.open_target.mem_nhds hz)).differentiableAt (by simp)
    have hder := ((hφ.differentiable (by simp) z.1).hasFDerivAt.mul hdc.hasFDerivAt).fderiv
    change fderiv ℝ Φ z.1 = _ at hder
    simp only [A,J,chartPull,hz,dif_pos,hder,add_apply,smul_apply,hWq,hJq,
      smul_eq_mul,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul]
    ring
  have hR : (fun z : Plane × Direction => Φ z.1 •
      (ψ z.2 * chartPull surface.regularFlat b e z)) =ᵐ[ν] C := by
    filter_upwards [q32_chartPull_ae_congr surface μ e hC,htar] with z hc hz
    simp only [chartPull,hz,dif_pos,directionProj_mk] at hc
    simp only [C,Φ,χe,chartPull,hz,dif_pos,hc,Complex.real_smul,Complex.ofReal_mul]
    ring
  have hNew : (fun z : Plane × Direction => φ z.1 •
      (ψ z.2 * chartPull surface.regularFlat (jχ+cχ : PhaseL2 surface μ) e z)) =ᵐ[ν]
      fun z => J z+C z := by
    filter_upwards [q32_chartPull_ae_congr surface μ e hAdd,htar] with z h hz
    simp only [chartPull,hz,dif_pos,Pi.add_apply] at h
    simp only [J,C,chartPull,hz,dif_pos,h,Complex.real_smul]
    ring
  change (∫ z, A z ∂ν) = -(∫ z : Plane × Direction,
    φ z.1 • (ψ z.2 * chartPull surface.regularFlat (jχ+cχ : PhaseL2 surface μ) e z) ∂ν)
  rw [integral_congr_ae hNew,integral_add iJ iC]
  rw [integral_congr_ae hL,integral_congr_ae hR,integral_add iA iJ] at hU
  linear_combination hU

#print axioms q32_axis_cutoff_product
end Q32.FlatSurface.FourierParallel
