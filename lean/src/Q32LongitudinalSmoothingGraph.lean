import Q32KernelTranslateL1
import Q32TransverseByRotation

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

private theorem q32_kernelAverage_sub (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (a : PhaseL2 surface μ) (k l : Plane → ℝ)
    (hk : Integrable k volume) (hl : Integrable l volume) :
    positionKernelAverage surface μ F (fun z => k z - l z) δ a =
      positionKernelAverage surface μ F k δ a - positionKernelAverage surface μ F l δ a := by
  unfold positionKernelAverage
  simp_rw [sub_smul]
  exact integral_sub (positionKernel_integrable_orbit surface μ F k hk δ a)
    (positionKernel_integrable_orbit surface μ F l hl δ a)

private theorem q32_kernelAverage_smul (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (a : PhaseL2 surface μ) (c : ℝ) (k : Plane → ℝ) :
    positionKernelAverage surface μ F (fun z => c * k z) δ a =
      c • positionKernelAverage surface μ F k δ a := by
  unfold positionKernelAverage
  simp_rw [mul_smul,integral_smul]

theorem q32_longitudinalSmoothingGraph (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) :
    Q32LongitudinalSmoothingGraphLeaf surface μ F := by
  intro δ a hδ ha
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add]
  let S := positionSmoothing surface μ F δ a
  have hS0 : koopman surface μ F 0 S = S := firstLimit_koopman_zero surface μ F S
  change Tendsto (fun t : ℝ => t⁻¹ • (koopman surface μ F t S - koopman surface μ F 0 S))
    (𝓝[≠] 0) (𝓝 (q32AxisSmooth surface μ F δ 1 a))
  rw [hS0,tendsto_iff_norm_sub_tendsto_zero]
  have ht : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), |t| < δ := by
    apply nhdsWithin_le_nhds
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
  have h (t : ℝ) (ht : |t| < δ) :
      t⁻¹ • (koopman surface μ F t S - S) - q32AxisSmooth surface μ F δ 1 a =
        positionKernelAverage surface μ F (q32KernelTranslateResidual δ t) (-δ) a := by
    let k (z : Plane) := planeKernel (z+(t/δ:ℝ))
    have hk : Integrable k volume := planeKernel_integrable.comp_add_right _
    have hres : Integrable (fun z => t⁻¹ * (k z - planeKernel z)) volume :=
      (hk.sub planeKernel_integrable).const_mul _
    have hde : Integrable (fun z => δ⁻¹ * positionDerivativeWeight 1 z) volume :=
      (positionDerivativeWeight_integrable _).const_mul _
    rw [q32_koopman_positionSmoothing_translate surface μ F δ t hδ ht a ha]
    change _ = positionKernelAverage surface μ F (fun z => t⁻¹ * (k z - planeKernel z) -
      δ⁻¹ * positionDerivativeWeight 1 z) (-δ) a
    rw [q32_kernelAverage_sub surface μ F (-δ) a _ _ hres hde,
      q32_kernelAverage_smul,q32_kernelAverage_smul,
      q32_kernelAverage_sub surface μ F (-δ) a _ _ hk planeKernel_integrable]
    rfl
  have hn : Tendsto (fun t => (∫ z : Plane, |q32KernelTranslateResidual δ t z|)*‖a‖)
      (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using (q32_kernelTranslateResidual_L1 δ hδ).mul
      (tendsto_const_nhds (x := ‖a‖))
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hn
  filter_upwards [ht] with t ht
  rw [h t ht]
  exact positionKernelAverage_norm_le surface μ F _ (q32_kernelTranslateResidual_integrable δ t) _ _

#print axioms q32_longitudinalSmoothingGraph
end Q32.FlatSurface.FourierParallel
