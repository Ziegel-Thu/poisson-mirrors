import Q32PositionOperator
import Q32AuxDiskShiftCommute

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem positionShift_koopman_commute_supported
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (S D : Set (RegularPhase surface))
    (t s β ρ : ℝ) (hρ : |t| + |s| < ρ)
    (hcover : ∀ q ∈ S, ∃ c : AuxFlatChart (RegularPart X sing),
      ∀ p : RegularPart X sing, p.val ∈ Metric.ball (phaseProj surface q) ρ → p ∈ c.val.source)
    (a : PhaseL2 surface μ) (ha : ∀ᵐ q ∂μ.liouville, q ∉ D → a q = 0)
    (hoff : ∀ q ∉ S, positionShiftMap surface μ F s β (F.map t q) ∉ D ∧
      F.map t (positionShiftMap surface μ F s β q) ∉ D) :
    koopman surface μ F t (positionShift surface μ F s β a) =
      positionShift surface μ F s β (koopman surface μ F t a) := by
  let I := F.map t
  let P := positionShiftMap surface μ F s β
  let hI := F.preserving t
  let hP := positionShiftMap_measurePreserving surface μ F s β
  have hh := positionShiftMap_commute_ae_on_safeSet surface μ F S t s 0 β ρ hρ hcover
  have heq : ∀ᵐ q ∂μ.liouville, q ∈ S → P (I q) = I (P q) := by
    filter_upwards [hh] with q hq hqS
    simpa only [positionShiftMap_zero_angle] using hq hqS
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (positionShift surface μ F s β a) hI,
    hI.quasiMeasurePreserving.ae_eq_comp (positionShift_coe_ae surface μ F s β a),
    positionShift_coe_ae surface μ F s β (koopman surface μ F t a),
    hP.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving a hI),
    (hP.comp hI).quasiMeasurePreserving.tendsto_ae ha,
    (hI.comp hP).quasiMeasurePreserving.tendsto_ae ha, heq]
    with q h₁ h₂ h₃ h₄ h₅ h₆ hq
  change koopman surface μ F t (positionShift surface μ F s β a) q =
    positionShift surface μ F s β a (I q) at h₁
  change positionShift surface μ F s β a (I q) = a (P (I q)) at h₂
  change koopman surface μ F t a (P q) = a (I (P q)) at h₄
  change P (I q) ∉ D → a (P (I q)) = 0 at h₅
  change I (P q) ∉ D → a (I (P q)) = 0 at h₆
  rw [h₁,h₂,h₃,h₄]
  by_cases hs : q ∈ S
  · rw [hq hs]
  · exact (h₅ (hoff q hs).1).trans (h₆ (hoff q hs).2).symm

/-- L² operator commutation on supported fields. Geometry is isolated into
a safe cover and a quantitative support-preservation assertion for the
two compositions at unit-kernel displacements. -/
theorem positionKernel_koopman_commute_supported
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (S D : Set (RegularPhase surface))
    (t δ ρ : ℝ) (hρ : |t| + |δ| < ρ)
    (k : Plane → ℝ) (hk : Integrable k volume)
    (hunit : ∀ z, 1 < ‖z‖ → k z = 0)
    (hcover : ∀ q ∈ S, ∃ c : AuxFlatChart (RegularPart X sing),
      ∀ p : RegularPart X sing, p.val ∈ Metric.ball (phaseProj surface q) ρ → p ∈ c.val.source)
    (a : PhaseL2 surface μ) (ha : ∀ᵐ q ∂μ.liouville, q ∉ D → a q = 0)
    (hoff : ∀ z : Plane, ‖z‖ ≤ 1 → ∀ q ∉ S,
      positionShiftMap surface μ F (δ * ‖z‖) z.arg (F.map t q) ∉ D ∧
      F.map t (positionShiftMap surface μ F (δ * ‖z‖) z.arg q) ∉ D) :
    koopman surface μ F t (positionKernelAverage surface μ F k δ a) =
      positionKernelAverage surface μ F k δ (koopman surface μ F t a) := by
  let U := (koopman surface μ F t).toContinuousLinearMap.restrictScalars ℝ
  unfold positionKernelAverage
  change U (∫ z : Plane, k z • positionShift surface μ F (δ * ‖z‖) z.arg a) = _
  rw [← U.integral_comp_comm (positionKernel_integrable_orbit surface μ F k hk δ a)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => by
    change U (k z • positionShift surface μ F (δ * ‖z‖) z.arg a) =
      k z • positionShift surface μ F (δ * ‖z‖) z.arg (koopman surface μ F t a)
    rw [U.map_smul]
    by_cases hz : ‖z‖ ≤ 1
    · have ht : |t| + |δ * ‖z‖| < ρ := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
        have hd : |δ| * ‖z‖ ≤ |δ| := mul_le_of_le_one_right (abs_nonneg δ) hz
        exact (add_le_add_right hd |t|).trans_lt hρ
      exact congrArg (k z • ·) (positionShift_koopman_commute_supported surface μ F S D
        t (δ * ‖z‖) z.arg ρ ht hcover a ha (hoff z hz))
    · rw [hunit z (not_le.mp hz),zero_smul,zero_smul])

#print axioms positionShift_koopman_commute_supported
#print axioms positionKernel_koopman_commute_supported
end Q32.FlatSurface.FourierParallel
