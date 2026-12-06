import FourierParallelPositionAverage
import AnalysisLocalPlaneKernel
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
namespace Q32.FlatSurface.FourierParallel

/-- Compactly supported C∞ functions have integrable directional derivatives. -/
theorem integrable_plane_fderiv_apply (g : ℂ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (v : ℂ) :
    Integrable (fun y => (fderiv ℝ g y) v) volume := by
  have hc : Continuous (fun y => (fderiv ℝ g y) v) :=
    ((ContinuousLinearMap.apply ℝ ℝ) v).continuous.comp
      (hg.continuous_fderiv (by simp))
  exact hc.integrable_of_hasCompactSupport (hgc.fderiv_apply ℝ v)

/-- Integration by parts against the constant one proves cancellation. -/
theorem integral_plane_fderiv_apply_eq_zero (g : ℂ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (v : ℂ) :
    (∫ y : ℂ, (fderiv ℝ g y) v) = 0 := by
  have hgi : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hgc
  have hdi := integrable_plane_fderiv_apply g hg hgc v
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure ℂ)) (f := fun _ : ℂ => (1 : ℝ)) (g := g) (v := v)
    (by simpa using (integrable_zero (α := ℂ) (ε := ℝ)))
    (by simpa using hdi) (by simpa using hgi)
    (by intro x hx; exact differentiableAt_const 1)
    (by intro x hx; exact hg.differentiable (by simp) x)
  simpa using h

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The global normalized candidate position smoother. Its definition on the
actual phase space and estimates require no chart choices. Chart identification
on a safe disk is a separate result. -/
def positionSmoothing (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (a : PhaseL2 surface μ) : PhaseL2 surface μ :=
  positionKernelAverage surface μ F planeKernel (-δ) a

theorem positionSmoothing_norm_le (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (a : PhaseL2 surface μ) :
    ‖positionSmoothing surface μ F δ a‖ ≤ ‖a‖ := by
  unfold positionSmoothing
  have h := positionKernelAverage_norm_le surface μ F planeKernel planeKernel_integrable (-δ) a
  simpa only [abs_of_nonneg (planeKernel_nonneg _), planeKernel_integral, one_mul] using h

theorem positionSmoothing_tendsto (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (a : PhaseL2 surface μ) :
    Tendsto (fun δ : ℝ => positionSmoothing surface μ F δ a) (𝓝 0) (𝓝 a) := by
  have h := positionKernelAverage_tendsto surface μ F planeKernel planeKernel_integrable a
  rw [planeKernel_integral, one_smul] at h
  have hn : Tendsto (fun δ : ℝ => -δ) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, neg_zero] using
      (show ContinuousAt (fun δ : ℝ => -δ) 0 from continuous_neg.continuousAt)
  exact h.comp hn

/-- Weight for the scaled directional derivative in the *input phase frame*.
In particular v=I is the transverse derivative in the manuscript; its
coincidence with δ times the local position derivative still requires local
smoothing identification. -/
def positionDerivativeWeight (v z : Plane) : ℝ := (fderiv ℝ planeKernel z) v

theorem positionDerivativeWeight_integrable (v : Plane) :
    Integrable (positionDerivativeWeight v) volume :=
  integrable_plane_fderiv_apply planeKernel planeKernel_smooth planeKernel_hasCompactSupport v

theorem positionDerivativeWeight_integral (v : Plane) :
    (∫ z : Plane, positionDerivativeWeight v z) = 0 :=
  integral_plane_fderiv_apply_eq_zero planeKernel planeKernel_smooth planeKernel_hasCompactSupport v

theorem positionDerivativeKernel_tendsto_zero (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (v : Plane) (a : PhaseL2 surface μ) :
    Tendsto (fun δ : ℝ => positionKernelAverage surface μ F (positionDerivativeWeight v) δ a)
      (𝓝 0) (𝓝 0) := by
  have h := positionKernelAverage_tendsto surface μ F (positionDerivativeWeight v)
    (positionDerivativeWeight_integrable v) a
  rwa [positionDerivativeWeight_integral, zero_smul] at h

#print axioms positionSmoothing_norm_le
#print axioms positionSmoothing_tendsto
#print axioms positionDerivativeKernel_tendsto_zero
end Q32.FlatSurface.FourierParallel
