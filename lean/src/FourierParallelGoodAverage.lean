import AnalysisLimitsGoodAverage
import FourierParallelFlowContinuous
import FourierParallelClearance
import FourierParallelFirstLimitPairing

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Actual good-orbit average of the actual Q32 geodesic flow. No continuity,
generator, area, or regularity of the cutoff is an input. -/
theorem regularFlow_good_average
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (hsing : sing.Nonempty)
    (L : ℝ) (hL : 0 ≤ L)
    (f : PhaseL2 surface μ) (hf : FlowInvariant F f)
    (H : ℝ) (hH : 0 ≤ H) (hbound : ∀ᵐ x ∂μ.liouville, ‖f x‖ ≤ H)
    (K : Set X) (hK : IsCompact K)
    (hfK : ∀ᵐ x ∂μ.liouville, phaseProj surface x ∉ K → f x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s δ : ℝ, 0 < s → 0 < δ →
      (∀ p : {x : X // x ∈ sing}, (L + 1) * δ < (surface.cone p).radius) →
      let T := s / δ
    let G := goodOrbitSet F.map (coneClearance surface) T (L * δ)
    let hG : MeasurableSet G := measurableSet_goodOrbitSet F.map (coneClearance surface) T (L * δ)
      (fun t => (coneClearance_measurable surface).comp (F.preserving t).measurable)
      (fun z => (coneClearance_along_flow_lipschitz surface μ F z).continuous)
    let a := cutoffL2 μ.liouville G hG f
    let g := timeAverageL2 μ.liouville F.map F.preserving T a
    let b := Lp.compMeasurePreserving (F.map (-T)) (F.preserving (-T)) a
    let U := koopmanL2Equiv μ.liouville F.map F.preserving F.zero F.add
    let K := (phaseProj surface ⁻¹' K) ∩ {x | L * δ < coneClearance surface x}
    0 < T ∧
      μ.liouville Gᶜ ≤ ENNReal.ofReal (2 * C * (s + δ ^ 2)) ∧
      ‖a‖ ≤ ‖f‖ ∧ ‖g‖ ≤ ‖f‖ ∧
      ‖g - f‖ ≤ H * Real.sqrt (2 * C * (s + δ ^ 2)) ∧
      (∀ᵐ x ∂μ.liouville, ‖g x‖ ≤ ‖f x‖) ∧
      a ∈ supportedL2 μ.liouville K ∧
      b ∈ supportedL2 μ.liouville K ∧
      g ∈ supportedL2 μ.liouville K ∧
      ∃ hdom : g ∈ strongGeneratorDom U,
        strongGenerator U ⟨g, hdom⟩ = T⁻¹ • (a - b) ∧
        ‖strongGenerator U ⟨g, hdom⟩‖ ≤ 2 * ‖f‖ / T ∧
        ‖strongGenerator U ⟨g, hdom⟩‖ ≤ 2 * ‖f‖ * δ / s ∧
        strongGenerator U ⟨g, hdom⟩ ∈ supportedL2 μ.liouville K := by
  obtain ⟨C, hC, harea⟩ := coneClearance_liouville_quadratic surface μ hsing
  have hL' : 0 < L + 1 := by positivity
  let S := phaseProj surface ⁻¹' K
  have hS : MeasurableSet S := by
    letI : ProperSpace X := surface.proper
    exact hK.isClosed.measurableSet.preimage
      (measurable_subtype_coe.comp (directionProj_measurable surface.regularFlat))
  have hfix (t : ℝ) : Lp.compMeasurePreserving (F.map t) (F.preserving t) f = f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving f (F.preserving t), hf t]
      with z hcomp hinv
    exact hcomp.trans hinv
  refine ⟨C * (L + 1) ^ 2, by positivity, ?_⟩
  intro s δ hs hδ hr
  have hB := harea ((L + 1) * δ) (mul_pos hL' hδ) hr
  rw [show C * ((L + 1) * δ) ^ 2 = C * (L + 1) ^ 2 * δ ^ 2 by ring] at hB
  exact good_time_average_abstract μ.liouville F.map F.preserving F.zero F.add
    (regularFlow_Lp_pullback_continuous surface μ F)
    (coneClearance surface) (coneClearance_measurable surface)
    (coneClearance_along_flow_lipschitz surface μ F)
    s δ L (C * (L + 1) ^ 2) hs hδ (by positivity) hB
    f hfix H ‖f‖ hH hbound le_rfl S hS hfK

/-- The explicit pair of time endpoints differentiates the concrete pullback
used by the existing chart and endpoint-pairing modules. -/
theorem regularFlow_timeAverage_hasDerivAt
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (T : ℝ) (hT : 0 < T) (a : PhaseL2 surface μ) :
    HasDerivAt
      (fun h : ℝ => koopman surface μ F h
        (timeAverageL2 μ.liouville F.map F.preserving T a))
      (T⁻¹ • (a - koopman surface μ F (-T) a)) 0 :=
  timeAverageL2_hasDerivAt μ.liouville F.map F.preserving F.zero F.add
    (regularFlow_Lp_pullback_continuous surface μ F) T hT a

/-- The derivative's endpoint representative also inherits an essential bound. -/
theorem regularFlow_timeAverage_endpoint_ae_bound
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (T : ℝ) (hT : 0 < T) (a : PhaseL2 surface μ)
    (H : ℝ) (ha : ∀ᵐ z ∂μ.liouville, ‖a z‖ ≤ H) :
    ∀ᵐ z ∂μ.liouville, ‖((T⁻¹ • (a - koopman surface μ F (-T) a)) :
      PhaseL2 surface μ) z‖ ≤ 2 * H / T := by
  let b := koopman surface μ F (-T) a
  have hb : ∀ᵐ z ∂μ.liouville, ‖b z‖ ≤ H := by
    filter_upwards [Lp.coeFn_compMeasurePreserving a (F.preserving (-T)),
      (F.preserving (-T)).quasiMeasurePreserving.tendsto_ae ha] with z hval hbd
    change b z = _ at hval
    change ‖a (F.map (-T) z)‖ ≤ H at hbd
    simpa only [hval, Function.comp_apply] using hbd
  change ∀ᵐ z ∂μ.liouville, ‖((T⁻¹ • (a - b)) : PhaseL2 surface μ) z‖ ≤ _
  filter_upwards [Lp.coeFn_smul (T⁻¹) (a - b), Lp.coeFn_sub a b, ha, hb]
    with z hs hd hx hy
  rw [hs, Pi.smul_apply, hd, Pi.sub_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hT.le), div_eq_mul_inv, mul_comm (2 * H) _]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (inv_nonneg.mpr hT.le)

/-- A finite cone atlas gives simultaneous radius admissibility as δ tends
to 0, so the preceding estimate can be used along any sufficiently small scale. -/
theorem coneClearance_radius_eventually_admissible
    (surface : EuclideanConeSurface X sing) (L : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝 0,
      ∀ p : {x : X // x ∈ sing}, (L + 1) * δ < (surface.cone p).radius := by
  apply Filter.eventually_all.mpr
  intro p
  have h : Continuous (fun δ : ℝ => (L + 1) * δ) := continuous_const.mul continuous_id
  exact h.continuousAt.eventually_lt continuousAt_const (by
    change (L + 1) * 0 < (surface.cone p).radius
    simpa using (surface.cone p).radius_pos)

#print axioms coneClearance_radius_eventually_admissible
#print axioms regularFlow_timeAverage_hasDerivAt
#print axioms regularFlow_timeAverage_endpoint_ae_bound
#print axioms regularFlow_good_average
end Q32.FlatSurface.FourierParallel
