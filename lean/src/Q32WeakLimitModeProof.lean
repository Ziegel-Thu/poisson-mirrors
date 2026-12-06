import Q32WeakLimitModeContract

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_signed_mode_functional
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : Q32SignedModeFunctional surface μ := by
  intro e φ hφ hc hs ψ ht j k c
  let ν := (volume : Measure Plane).restrict e.val.target
  let V := ht.toLp (flowChartTest surface e φ ψ)
  let dx (z : Plane) := (fderiv ℝ φ z) 1
  let dy (z : Plane) := (fderiv ℝ φ z) Complex.I
  have hdx : MemLp dx 2 ν :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hc.fderiv_apply ℝ (1 : Plane))).restrict _
  have hdy : MemLp dy 2 ν :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hc.fderiv_apply ℝ Complex.I)).restrict _
  let Tx := (q32_chartCoeffProbe_memLp surface μ e j dx hdx).toLp
    (flowChartTest surface e dx (fourier (-j)))
  let Ty := (q32_chartCoeffProbe_memLp surface μ e j dy hdy).toLp
    (flowChartTest surface e dy (fourier (-j)))
  let M := ∫ θ : Direction, ψ θ * fourier k θ ∂angleHaar
  let L (u : PhaseL2 surface μ) :=
    M * ((- inner ℂ Tx u - c * inner ℂ Ty u) / 2)
  have hL : Continuous L := by
    dsimp only [L]
    exact continuous_const.mul
      ((((continuous_const.inner continuous_id).neg).sub
        (continuous_const.mul (continuous_const.inner continuous_id))).div_const _)
  refine ⟨fun u => star (L u), continuous_star.comp hL, ?_⟩
  intro f hf W gx gy hx hy hW
  letI : ProperSpace X := surface.proper
  have hloc := ae_restrict_of_ae
    (s := {q | directionProj surface.regularFlat q ∈ e.val.source}) hf.coeFn_toLp
  rw [μ.liouville_chart e] at hloc
  have hsrc := (parallelDirectionChartMap_measurableEmbedding surface.regularFlat e).ae_map_iff.mp hloc
  have hfull : chartPull surface.regularFlat (hf.toLp f) e =ᵐ[ν.prod angleHaar]
      chartPull surface.regularFlat f e := by
    rw [← (parallelChartProductMap_measurePreserving surface.regularFlat μ e).map_eq]
    apply (parallelChartProductMap_measurableEmbedding e).ae_map_iff.mpr
    filter_upwards [hsrc] with w hw
    rw [chartPull_parallelChartProductMap, chartPull_parallelChartProductMap]
    exact hw
  have hfcoe : chartCoeff surface.regularFlat (hf.toLp f) e j =ᵐ[ν]
      chartCoeff surface.regularFlat f e j := by
    filter_upwards [Measure.ae_ae_of_ae_prod hfull] with z hz
    change (∫ θ : Direction, fourier (-j) θ • chartPull surface.regularFlat (hf.toLp f) e (z, θ)
        ∂angleHaar) =
      (∫ θ : Direction, fourier (-j) θ • chartPull surface.regularFlat f e (z, θ) ∂angleHaar)
    apply integral_congr_ae
    filter_upwards [hz] with θ hθ
    rw [hθ]
  have hxpair : inner ℂ Tx (hf.toLp f) = -(∫ z, φ z • gx z ∂ν) := by
    rw [show inner ℂ Tx (hf.toLp f) =
      (∫ z, dx z • chartCoeff surface.regularFlat (hf.toLp f) e j z ∂ν) from
      q32_chartCoeffProbe_pairing surface μ e j dx hdx (hf.toLp f)]
    exact (integral_congr_ae (hfcoe.mono fun z hz => by rw [hz])).trans (hx.2.2 φ hφ hc hs)
  have hypair : inner ℂ Ty (hf.toLp f) = -(∫ z, φ z • gy z ∂ν) := by
    rw [show inner ℂ Ty (hf.toLp f) =
      (∫ z, dy z • chartCoeff surface.regularFlat (hf.toLp f) e j z ∂ν) from
      q32_chartCoeffProbe_pairing surface μ e j dy hdy (hf.toLp f)]
    exact (integral_congr_ae (hfcoe.mono fun z hz => by rw [hz])).trans (hy.2.2 φ hφ hc hs)
  have hpair := flowChartTest_pairing_eq_integral surface μ W (Lp.memLp W) e φ ψ ht
  rw [Lp.toLp_coeFn] at hpair
  have hsep : (∫ w : Plane × Direction, φ w.1 •
      (ψ w.2 * chartPull surface.regularFlat W e w) ∂(ν.prod angleHaar)) =
      (∫ z, φ z • ((gx z + c * gy z) / 2) ∂ν) * M := by
    rw [← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards [hW] with w hw
    rw [hw]
    simp only [Complex.real_smul]
    ring
  have ix : Integrable (fun z => φ z • gx z) ν :=
    Recurrence.integrable_interior_test_smul _ _ hx.2.1 φ hφ.continuous hc hs
  have iy : Integrable (fun z => φ z • gy z) ν :=
    Recurrence.integrable_interior_test_smul _ _ hy.2.1 φ hφ.continuous hc hs
  have hint : (∫ z, φ z • ((gx z + c * gy z) / 2) ∂ν) =
      ((∫ z, φ z • gx z ∂ν) + c * (∫ z, φ z • gy z ∂ν)) / 2 := by
    have hfun (z : Plane) : φ z • ((gx z + c * gy z) / 2) =
        ((φ z • gx z) + c * (φ z • gy z)) / 2 := by
      simp only [Complex.real_smul]
      ring
    simp_rw [hfun]
    rw [integral_div, integral_add ix (iy.const_mul c), integral_const_mul]
  change inner ℂ V W = _ at hpair
  change inner ℂ W V = star (L (hf.toLp f))
  rw [← inner_conj_symm, starRingEnd_apply]
  congr 1
  rw [hpair, hsep, hint]
  dsimp only [L]
  rw [hxpair, hypair]
  ring

#print axioms q32_signed_mode_functional
end Q32.FlatSurface.FourierParallel
