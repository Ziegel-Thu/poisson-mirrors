import FourierParallelPositionIntegralChart
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

private theorem q32_ae_along_positionShifts (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) (t : ℝ)
    (P : RegularPhase surface → Prop) (hp : ∀ᵐ z ∂μ.liouville, P z) :
    ∀ᵐ z ∂μ.liouville, ∀ᵐ v : Plane ∂volume,
      P (positionShiftMap surface μ F (t * ‖v‖) v.arg z) := by
  letI := regularPhase_sigmaFinite surface μ
  have h : MeasurePreserving
      (fun p : Plane × RegularPhase surface =>
        (p.1,positionShiftMap surface μ F (t * ‖p.1‖) p.1.arg p.2))
      ((volume : Measure Plane).prod μ.liouville) ((volume : Measure Plane).prod μ.liouville) :=
    (MeasurePreserving.id volume).skew_product
      (positionShiftMap_planeParameter_measurable surface μ F t)
      (Eventually.of_forall fun v : Plane => (positionShiftMap_measurePreserving surface μ F (t * ‖v‖) v.arg).map_eq)
  have h' := h.quasiMeasurePreserving.tendsto_ae
    (Measure.quasiMeasurePreserving_snd.tendsto_ae hp)
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae h')

/-- The actual global signed kernel averaging operator respects the
essential height bound with its L¹ constant, even at unsafe centers.
No invariance assumption on the input. -/
theorem q32_positionKernel_ae_height (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (k : Plane → ℝ) (hk : Integrable k volume) (hkm : Measurable k)
    (t : ℝ) (a : PhaseL2 surface μ) (H : ℝ) (ha : ∀ᵐ z ∂μ.liouville, ‖a z‖ ≤ H) :
    ∀ᵐ z ∂μ.liouville, ‖positionKernelAverage surface μ F k t a z‖ ≤
      (∫ v : Plane, ‖k v‖) * H := by
  filter_upwards [positionKernelAverage_coe_ae surface μ F k hk hkm t a,
    q32_ae_along_positionShifts surface μ F t (fun z => ‖a z‖ ≤ H) ha] with z hz hθ
  rw [hz,← integral_mul_const]
  apply norm_integral_le_of_norm_le (hk.norm.mul_const H)
  filter_upwards [hθ] with v hv
  exact (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

/-- Support expansion uses the actual one-Lipschitz position path, not
a chart-local identity, so it also holds near the cone points. -/
theorem q32_positionKernel_ae_support (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (k : Plane → ℝ) (hk : Integrable k volume) (hkm : Measurable k)
    (hunit : ∀ v, 1 < ‖v‖ → k v = 0) (t : ℝ) (a : PhaseL2 surface μ) (K : Set X)
    (ha : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → a z = 0) :
    ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ Metric.cthickening |t| K →
      positionKernelAverage surface μ F k t a z = 0 := by
  filter_upwards [positionKernelAverage_coe_ae surface μ F k hk hkm t a,
    q32_ae_along_positionShifts surface μ F t
      (fun z => phaseProj surface z ∉ K → a z = 0) ha] with z hz hs hnot
  rw [hz]
  apply integral_eq_zero_of_ae
  filter_upwards [hs] with v hv
  by_cases hu : ‖v‖ ≤ 1
  · have hdist := positionShiftMap_base_dist_le surface μ F (t * ‖v‖) v.arg z
    rw [abs_mul,abs_of_nonneg (norm_nonneg _)] at hdist
    have hle := hdist.trans (mul_le_of_le_one_right (abs_nonneg t) hu)
    have hn : phaseProj surface (positionShiftMap surface μ F (t * ‖v‖) v.arg z) ∉ K := by
      intro hmem
      apply hnot
      exact Metric.mem_cthickening_of_dist_le _ _ _ _ hmem (by simpa [dist_comm] using hle)
    rw [hv hn,smul_zero]; rfl
  · rw [hunit v (lt_of_not_ge hu),zero_smul]; rfl

#print axioms q32_positionKernel_ae_height
#print axioms q32_positionKernel_ae_support
end Q32.FlatSurface.FourierParallel
