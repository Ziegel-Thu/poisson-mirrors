import FourierParallelPositionConvolution
import AnalysisLocalSmoothDerivative
import ParallelCoefficient

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal ContDiff
namespace Q32.FlatSurface.FourierParallel

private theorem positionDerivativeWeight_continuous (v : Plane) :
    Continuous (positionDerivativeWeight v) :=
  ((ContinuousLinearMap.apply ℝ ℝ) v).continuous.comp
    (planeKernel_smooth.continuous_fderiv (by simp))

private theorem positionDerivativeWeight_unitSupport (v z : Plane) (hz : 1 < ‖z‖) :
    positionDerivativeWeight v z = 0 := by
  have hc := planeKernel_hasCompactSupport.fderiv_apply ℝ v
  have hs : tsupport (positionDerivativeWeight v) ⊆ tsupport planeKernel :=
    tsupport_fderiv_apply_subset ℝ v
  have hnot : z ∉ tsupport (positionDerivativeWeight v) := by
    intro h
    have hh := planeKernel_tsupport (hs h)
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    exact (not_le_of_gt hz) hh
  exact image_eq_zero_of_notMem_tsupport hnot

private theorem rotate_derivativeWeight (θ : Direction) (v z : Plane) :
    let R : Plane ≃ₗᵢ[ℝ] Plane := _root_.rotation θ.toCircle
    positionDerivativeWeight (R v) (R z) = positionDerivativeWeight v z := by
  let R : Plane ≃ₗᵢ[ℝ] Plane := _root_.rotation θ.toCircle
  have hfun : (fun z : Plane => planeKernel (R z)) = planeKernel :=
    funext (fun y => planeKernel_radial _ _ (R.norm_map y))
  have hd : HasFDerivAt (fun z : Plane => planeKernel (R z))
      ((fderiv ℝ planeKernel (R z)).comp R.toContinuousLinearEquiv.toContinuousLinearMap) z :=
    ((planeKernel_smooth.differentiable (by simp) (R z)).hasFDerivAt).comp z
      R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  rw [hfun] at hd
  have he := congrArg (fun L : Plane →L[ℝ] ℝ => L v) hd.fderiv
  change positionDerivativeWeight v z = positionDerivativeWeight (R v) (R z) at he
  exact he.symm

private theorem derivative_plane_change_variables (δ : ℝ) (hδ : 0 < δ)
    (θ : Direction) (v : Plane) (f : Plane → ℂ) (x : Plane) :
    (∫ z : Plane, positionDerivativeWeight v z • f (x + (-δ) • (directionVector θ * z))) =
      δ • planeSmoothDeriv δ (directionVector θ * v) f x := by
  let R : Plane ≃ₗᵢ[ℝ] Plane := _root_.rotation θ.toCircle
  let H (z : Plane) := positionDerivativeWeight (R v) z • f (x - δ • z)
  have hR (z : Plane) : R z = directionVector θ * z := rfl
  have h₁ : (fun z : Plane =>
      positionDerivativeWeight v z • f (x + (-δ) • (directionVector θ * z))) =
      fun z => H (R z) := by
    funext z
    unfold H
    rw [show positionDerivativeWeight (R v) (R z) = positionDerivativeWeight v z from
      rotate_derivativeWeight θ v z, hR, neg_smul, sub_eq_add_neg]
  rw [h₁, R.measurePreserving.integral_comp R.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  let J (z : Plane) := planeKernelDerivScaled δ (R v) z • f (x - z)
  have hscale := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane) H hδ.le
  rw [Complex.finrank_real_complex] at hscale
  have h₂ : J = fun z : Plane => (δ⁻¹)^3 • H (δ⁻¹ • z) := by
    funext z
    simp only [J, H, planeKernelDerivScaled_eq δ hδ, positionDerivativeWeight]
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  change (∫ z, H z) = δ • (∫ z, J z)
  rw [h₂, integral_smul, hscale, smul_smul, smul_smul]
  have hconst : δ * δ⁻¹ ^ 3 * δ ^ 2 = 1 := by field_simp
  rw [hconst, one_smul]

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The planar L² premise is available for a.e. angle by the actual
Liouville chart formula and zero extension outside the chart. -/
theorem position_chart_fiber_memLp
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (e : DirectionChart (RegularPart X sing)) (a : PhaseL2 surface μ) :
    ∀ᵐ θ ∂angleHaar,
      MemLp (fun x : Plane => chartPull surface.regularFlat a e (x,θ)) 2
        (volume : Measure Plane) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  letI : IsProbabilityMeasure angleHaar := by
    change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
    infer_instance
  have hm := chartPull_memLp_two surface μ a (Lp.memLp a) e
  have hi := hm.integrable_norm_pow (p := 2) (by norm_num)
  filter_upwards [hi.prod_left_ae, hm.aestronglyMeasurable.prodMk_right] with θ hiθ hmθ
  let f := fun x : Plane => chartPull surface.regularFlat a e (x,θ)
  have hmem : MemLp f 2 ((volume : Measure Plane).restrict e.val.target) :=
    (memLp_two_iff_integrable_sq_norm hmθ).mpr hiθ
  have heq : e.val.target.indicator f = f := by
    funext x
    by_cases hx : x ∈ e.val.target
    · exact Set.indicator_of_mem hx _
    · simp [f, chartPull, hx]
  change MemLp f 2 (volume : Measure Plane)
  rw [← heq, memLp_indicator_iff_restrict e.val.open_target.measurableSet]
  exact hmem

#print axioms position_chart_fiber_memLp
/-- The global cancelling kernel really is δ times the directional
derivative of the local planar convolution. The remaining fiberwise
L² premise is the ordinary planar slice condition. -/
theorem positionDerivativeKernel_eq_chart_fderiv
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (e : DirectionChart (RegularPart X sing)) (δ ρ : ℝ) (hδ : 0 < δ) (hρ : δ < ρ)
    (v : Plane) (a : PhaseL2 surface μ) :
    ∀ᵐ q ∂μ.liouville, ∀ hp : directionProj surface.regularFlat q ∈ e.val.source,
      (∀ p : RegularPart X sing, p.val ∈ Metric.ball (phaseProj surface q) ρ → p ∈ e.val.source) →
      let w := directionLocalEquiv surface.regularFlat e ⟨q,hp⟩
      let f := fun x : Plane => chartPull surface.regularFlat a e (x,w.2)
      MemLp f 2 (volume : Measure Plane) →
      positionKernelAverage surface μ F (positionDerivativeWeight v) (-δ) a q =
        δ • (fderiv ℝ (planeSmooth δ f) (e.val w.1)) (directionVector w.2 * v) := by
  filter_upwards [positionKernelAverage_chart_eq surface μ F e (positionDerivativeWeight v)
    (positionDerivativeWeight_integrable v) (positionDerivativeWeight_continuous v).measurable
    (positionDerivativeWeight_unitSupport v) (-δ) ρ (by simpa [abs_of_pos hδ] using hρ) a]
    with q hq
  intro hp hb
  dsimp only
  let w := directionLocalEquiv surface.regularFlat e ⟨q,hp⟩
  let f := fun x : Plane => chartPull surface.regularFlat a e (x,w.2)
  intro hf
  change positionKernelAverage surface μ F (positionDerivativeWeight v) (-δ) a q =
    δ • (fderiv ℝ (planeSmooth δ f) (e.val w.1)) (directionVector w.2 * v)
  rw [← planeSmoothDeriv_eq_fderiv δ hδ _ f hf]
  exact (hq hp hb).trans (derivative_plane_change_variables δ hδ w.2 v f (e.val w.1))

private theorem position_chart_fiber_memLp_ae_phase
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (e : DirectionChart (RegularPart X sing)) (a : PhaseL2 surface μ) :
    ∀ᵐ q ∂μ.liouville, ∀ hp : directionProj surface.regularFlat q ∈ e.val.source,
      let w := directionLocalEquiv surface.regularFlat e ⟨q,hp⟩
      MemLp (fun x : Plane => chartPull surface.regularFlat a e (x,w.2)) 2
        (volume : Measure Plane) := by
  letI : ProperSpace X := surface.proper
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  letI : IsProbabilityMeasure angleHaar := by
    change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
    infer_instance
  let V := {q : RegularPhase surface | directionProj surface.regularFlat q ∈ e.val.source}
  have hV : MeasurableSet V := (isOpen_directionProj_source surface.regularFlat e).measurableSet
  have hres : ∀ᵐ q ∂μ.liouville.restrict V, ∀ hp : q ∈ V,
      let w := directionLocalEquiv surface.regularFlat e ⟨q,hp⟩
      MemLp (fun x : Plane => chartPull surface.regularFlat a e (x,w.2)) 2
        (volume : Measure Plane) := by
    change ∀ᵐ q ∂μ.liouville.restrict
      {q | directionProj surface.regularFlat q ∈ e.val.source}, _
    rw [μ.liouville_chart e]
    apply (parallelDirectionChartMap_measurableEmbedding surface.regularFlat e).ae_map_iff.mpr
    have h := (Measure.quasiMeasurePreserving_snd
      (μ := μ.area.comap (Subtype.val : e.val.source → RegularPart X sing))
      (ν := angleHaar)).tendsto_ae (position_chart_fiber_memLp surface μ e a)
    filter_upwards [h] with w hw
    intro hp
    change MemLp (fun x : Plane => chartPull surface.regularFlat a e (x,w.2)) 2 (volume : Measure Plane) at hw
    simpa only [directionChartMap, directionLocalEquiv_mk] using hw
  exact ((ae_restrict_iff' hV).mp hres).mono (fun q h hp => h hp hp)

/-- This is the a.e. phase version, with the fiberwise L² condition
discharged by the project’s original local-product measure. -/
theorem positionDerivativeKernel_eq_chart_fderiv_ae
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (e : DirectionChart (RegularPart X sing)) (δ ρ : ℝ) (hδ : 0 < δ) (hρ : δ < ρ)
    (v : Plane) (a : PhaseL2 surface μ) :
    ∀ᵐ q ∂μ.liouville, ∀ hp : directionProj surface.regularFlat q ∈ e.val.source,
      (∀ p : RegularPart X sing, p.val ∈ Metric.ball (phaseProj surface q) ρ → p ∈ e.val.source) →
      let w := directionLocalEquiv surface.regularFlat e ⟨q,hp⟩
      let f := fun x : Plane => chartPull surface.regularFlat a e (x,w.2)
      positionKernelAverage surface μ F (positionDerivativeWeight v) (-δ) a q =
        δ • (fderiv ℝ (planeSmooth δ f) (e.val w.1)) (directionVector w.2 * v) := by
  filter_upwards [positionDerivativeKernel_eq_chart_fderiv surface μ F e δ ρ hδ hρ v a,
    position_chart_fiber_memLp_ae_phase surface μ e a] with q hq hf
  intro hp hb
  exact hq hp hb (hf hp)

#print axioms positionDerivativeKernel_eq_chart_fderiv_ae
#print axioms positionDerivativeKernel_eq_chart_fderiv
end Q32.FlatSurface.FourierParallel
