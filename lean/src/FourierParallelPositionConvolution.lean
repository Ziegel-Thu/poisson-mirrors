import FourierParallelPositionIntegralChart
import FourierParallelPositionKernels
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal ContDiff
namespace Q32.FlatSurface.FourierParallel

theorem planeKernel_unitSupport (z : Plane) (hz : 1 < ‖z‖) : planeKernel z = 0 := by
  by_contra h
  have hs : z ∈ tsupport planeKernel := subset_tsupport _ h
  have hc := planeKernel_tsupport hs
  rw [Metric.mem_closedBall, dist_zero_right] at hc
  exact (not_le_of_gt hz) hc

/-- Relative displacement kernel becomes the ordinary radial plane
convolution in every flat chart containing the required ball. -/
private theorem radial_plane_change_variables (δ : ℝ) (hδ : 0 < δ) (θ : Direction)
    (f : Plane → ℂ) (x : Plane) :
    (∫ z : Plane, planeKernel z • f (x + (-δ) • (directionVector θ * z))) =
    ∫ y : Plane, planeKernelScaled δ y • f (x - y) := by
  let R : Plane ≃ₗᵢ[ℝ] Plane := _root_.rotation θ.toCircle
  let H (z : Plane) := planeKernel z • f (x - δ • z)
  have hR (z : Plane) : R z = directionVector θ * z := rfl
  have hrad (z : Plane) : planeKernel (R z) = planeKernel z :=
    planeKernel_radial _ _ (R.norm_map z)
  have h₁ : (fun z : Plane => planeKernel z • f (x + (-δ) • (directionVector θ * z))) =
      H ∘ R := by
    funext z
    simp only [Function.comp_apply]
    unfold H
    rw [hrad, hR, neg_smul, sub_eq_add_neg]
  rw [h₁]
  change (∫ z : Plane, H (R z)) = _
  rw [R.measurePreserving.integral_comp R.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  let J (z : Plane) := planeKernelScaled δ z • f (x - z)
  have hscale := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane) H hδ.le
  rw [Complex.finrank_real_complex] at hscale
  have h₂ : J = fun z : Plane => (δ⁻¹)^2 • H (δ⁻¹ • z) := by
    funext z
    simp only [J, H, planeKernelScaled]
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  change ∫ z, H z = ∫ z, J z
  rw [h₂, integral_smul, hscale, smul_smul, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, one_smul]

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Exact normalized manuscript convolution on suitable chart balls. The
agreement is an a.e. statement in the original Liouville measure. -/
theorem positionSmoothing_eq_planar_convolution (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (e : DirectionChart (RegularPart X sing)) (δ ρ : ℝ) (hδ : 0 < δ) (hρ : δ < ρ)
    (a : PhaseL2 surface μ) :
    ∀ᵐ q ∂μ.liouville, ∀ hp : directionProj surface.regularFlat q ∈ e.val.source,
      (∀ p : RegularPart X sing, p.val ∈ Metric.ball (phaseProj surface q) ρ →
        p ∈ e.val.source) →
      let w := directionLocalEquiv surface.regularFlat e ⟨q,hp⟩
      positionSmoothing surface μ F δ a q =
        ∫ y : Plane, planeKernelScaled δ y • chartPull surface.regularFlat a e
          (e.val w.1 - y, w.2) := by
  filter_upwards [positionKernelAverage_chart_eq surface μ F e planeKernel
    planeKernel_integrable planeKernel_smooth.continuous.measurable planeKernel_unitSupport
    (-δ) ρ (by simpa [abs_of_pos hδ] using hρ) a] with q hq
  intro hp hb
  let w := directionLocalEquiv surface.regularFlat e ⟨q,hp⟩
  exact (hq hp hb).trans (radial_plane_change_variables δ hδ w.2
    (fun x => chartPull surface.regularFlat a e (x,w.2)) (e.val w.1))

/-- In particular the smoothed good-segment average remains zero up to
clearance (L−1)δ whenever the average vanishes up to Lδ. -/
theorem positionSmoothing_clearance (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ L : ℝ) (hδ : 0 < δ) (a : PhaseL2 surface μ)
    (ha : ∀ᵐ q ∂μ.liouville, coneClearance surface q ≤ L * δ → a q = 0) :
    ∀ᵐ q ∂μ.liouville, coneClearance surface q ≤ (L - 1) * δ →
      positionSmoothing surface μ F δ a q = 0 := by
  have h := positionKernelAverage_clearance surface μ F planeKernel planeKernel_integrable
    planeKernel_unitSupport (-δ) (L * δ) a ha
  simpa only [positionSmoothing, abs_neg, abs_of_pos hδ, sub_mul, one_mul] using h

#print axioms positionSmoothing_clearance
#print axioms positionSmoothing_eq_planar_convolution
end Q32.FlatSurface.FourierParallel
