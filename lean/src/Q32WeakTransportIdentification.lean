import Q32FirstExtractionComposition
import FourierParallelStrongTransport

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- A norm-vanishing sequence of true derivatives gives the exact local
zero transport equation at the weak limit. -/
theorem q32_localTransport_zero_of_weak (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (u b : ℕ → PhaseL2 surface μ) (g : PhaseL2 surface μ)
    (hu : q32InnerWeak u g) (hb : Tendsto b atTop (𝓝 0))
    (hg : ∀ n, HasDerivAt (fun t : ℝ => koopman surface μ F t (u n)) (b n) 0) :
    HasLocalTransport surface g 0 := by
  intro e φ hφ hc hs ψ hψ
  obtain ⟨ht,hd,hTest⟩ := flowChartTest_has_strong_derivative surface μ F e φ hφ hc hs ψ hψ
  let v := ht.toLp (flowChartTest surface e φ ψ)
  let dv := hd.toLp (flowChartDerivative surface e φ ψ)
  have heq (n : ℕ) : inner ℂ dv (u n) = -inner ℂ v (b n) := by
    have h := firstLimit_generator_skew surface μ F (u n) v (b n) dv (hg n) hTest
    exact eq_neg_of_add_eq_zero_left (by
      change inner ℂ v (b n) = -inner ℂ dv (u n) at h
      rw [h,add_neg_cancel])
  have hzero : Tendsto (fun n => inner ℂ dv (u n)) atTop (𝓝 0) := by
    simp_rw [heq]
    have hcont : Continuous (fun z : PhaseL2 surface μ => inner ℂ v z) :=
      continuous_const.inner continuous_id
    simpa only [inner_zero_right, neg_zero, Function.comp_apply] using
      (hcont.continuousAt.tendsto.comp hb).neg
  have hi : firstLinearPairing surface μ g dv = 0 :=
    tendsto_nhds_unique (hu dv) hzero
  have hright := flowChartDerivative_pairing_eq_integral surface μ g (Lp.memLp g) e φ ψ hd
  rw [Lp.toLp_coeFn] at hright
  rw [show dv = hd.toLp (flowChartDerivative surface e φ ψ) from rfl, hright] at hi
  simpa [chartPull] using hi

#print axioms q32_localTransport_zero_of_weak
end Q32.FlatSurface.FourierParallel
