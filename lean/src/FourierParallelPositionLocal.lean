import FourierParallelPositionAverage
import FourierParallelChartOrbitInterval
import FourierParallelClearance
import AnalysisLimitsSafeSupport

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The underlying state map of the position shift. -/
def positionShiftMap (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (t β : ℝ) (q : RegularPhase surface) : RegularPhase surface :=
  fiberRotate surface.regularFlat ((-β : ℝ) : Direction)
    (F.map t (fiberRotate surface.regularFlat (β : Direction) q))

theorem positionShiftMap_chart
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (e : DirectionChart (RegularPart X sing))
    (p : RegularPart X sing) (hp : p ∈ e.val.source) (θ : Direction)
    (t β ρ : ℝ) (hρ : |t| < ρ)
    (hball : ∀ x : RegularPart X sing, x.val ∈ Metric.ball p.val ρ → x ∈ e.val.source)
    (hg : directionMk surface.regularFlat e p hp (θ + (β : Direction)) ∈ F.good) :
    let y := e.val p + t • directionVector (θ + (β : Direction))
    ∃ hy : y ∈ e.val.target,
      positionShiftMap surface μ F t β (directionMk surface.regularFlat e p hp θ) =
        directionMk surface.regularFlat e (e.val.symm y) (e.val.map_target hy) θ := by
  let q := directionMk surface.regularFlat e p hp (θ + (β : Direction))
  have hball' : ∀ x : RegularPart X sing, x.val ∈ Metric.ball (phaseProj surface q) ρ →
      x ∈ e.val.source := by simpa only [q, phaseProj, directionProj_mk] using hball
  have hc := regularFlow_chart_mem_of_ball surface μ F e q |t| ρ hρ hball'
  have hz : (0 : ℝ) ∈ Icc (-|t|) |t| := ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩
  have ht : t ∈ Icc (-|t|) |t| := abs_le.mp le_rfl
  let c (s : ℝ) (hs : s ∈ Icc (-|t|) |t|) :=
    directionLocalEquiv surface.regularFlat e ⟨F.map s q, hc s hs⟩
  have h0 : c 0 hz = (⟨p, hp⟩, θ + (β : Direction)) := by
    have hsub : (⟨F.map 0 q, hc 0 hz⟩ :
        {z : RegularPhase surface // directionProj surface.regularFlat z ∈ e.val.source}) =
          ⟨q, hp⟩ := Subtype.ext (F.zero q)
    unfold c
    rw [hsub]
    exact directionLocalEquiv_mk surface.regularFlat e p hp _
  have hstraight := regularFlow_chart_straight_on_Icc surface μ F e q hg
    |t| (abs_nonneg t) hc t ht
  change (c t ht).2 = (c 0 hz).2 ∧
    e.val (c t ht).1 = e.val (c 0 hz).1 + t • directionVector (c 0 hz).2 at hstraight
  rw [h0] at hstraight
  obtain ⟨hθ, he⟩ := hstraight
  let y := e.val p + t • directionVector (θ + (β : Direction))
  change e.val (c t ht).1 = y at he
  have hy : y ∈ e.val.target := he ▸ e.val.map_source (c t ht).1.property
  refine ⟨hy, ?_⟩
  have hre : directionMk surface.regularFlat e (c t ht).1
      (c t ht).1.property (c t ht).2 = F.map t q :=
    congrArg Subtype.val ((directionLocalEquiv surface.regularFlat e).symm_apply_apply
      ⟨F.map t q, hc t ht⟩)
  have hbase : ((c t ht).1 : RegularPart X sing) = e.val.symm y :=
    (e.val.left_inv (c t ht).1.property).symm.trans (congrArg e.val.symm he)
  unfold positionShiftMap
  rw [fiberRotate_mk]
  change fiberRotate surface.regularFlat ((-β : ℝ) : Direction) (F.map t q) = _
  rw [← hre, fiberRotate_mk, hθ, Real.Angle.coe_neg, add_neg_cancel_right]
  congr 1

theorem positionShiftMap_measurePreserving (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) (t β : ℝ) :
    MeasurePreserving (positionShiftMap surface μ F t β) μ.liouville μ.liouville := by
  letI : ProperSpace X := surface.proper
  exact (fiberRotate_measurePreserving surface.regularFlat μ _).comp
    ((F.preserving t).comp (fiberRotate_measurePreserving surface.regularFlat μ _))

theorem positionShift_coe_ae (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (t β : ℝ) (a : PhaseL2 surface μ) :
    (fun q => positionShift surface μ F t β a q) =ᵐ[μ.liouville]
      (fun q => a (positionShiftMap surface μ F t β q)) := by
  letI : ProperSpace X := surface.proper
  let R := fiberRotate_measurePreserving surface.regularFlat μ (β : Direction)
  let R' := fiberRotate_measurePreserving surface.regularFlat μ ((-β : ℝ) : Direction)
  change (fun q => Lp.compMeasurePreserving _ R
    (Lp.compMeasurePreserving _ (F.preserving t) (Lp.compMeasurePreserving _ R' a)) q) =ᵐ[_] _
  rw [← Lp.compMeasurePreserving_comp_apply a R' (F.preserving t),
    ← Lp.compMeasurePreserving_comp_apply a (R'.comp (F.preserving t)) R]
  exact Lp.coeFn_compMeasurePreserving a ((R'.comp (F.preserving t)).comp R)

theorem positionShiftMap_base_dist_le (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (t β : ℝ) (q : RegularPhase surface) :
    dist (phaseProj surface (positionShiftMap surface μ F t β q)) (phaseProj surface q) ≤ |t| := by
  have hd := (regularFlow_phaseProj_lipschitz surface μ F
    (fiberRotate surface.regularFlat (β : Direction) q)).dist_le_mul t 0
  simpa only [positionShiftMap, phaseProj, fiberRotate_proj, F.zero, NNReal.coe_one,
    one_mul, Real.dist_eq, sub_zero] using hd

/-- The kernel operator for a field supported in the safe region has a full
clearance collar; no derivative or convolution identity is needed here. -/
theorem positionKernelAverage_clearance (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (k : Plane → ℝ) (hk : Integrable k volume) (hunit : ∀ y, 1 < ‖y‖ → k y = 0)
    (δ c : ℝ) (a : PhaseL2 surface μ)
    (ha : ∀ᵐ q ∂μ.liouville, coneClearance surface q ≤ c → a q = 0) :
    ∀ᵐ q ∂μ.liouville, coneClearance surface q ≤ c - |δ| →
      positionKernelAverage surface μ F k δ a q = 0 := by
  let S : Set (RegularPhase surface) := {q | c - |δ| < coneClearance surface q}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (coneClearance_measurable surface)
  have havg : positionKernelAverage surface μ F k δ a ∈ supportedL2 μ.liouville S := by
    apply integral_mem_supportedL2 μ.liouville S hS volume _
      (positionKernel_integrable_orbit surface μ F k hk δ a)
    apply Eventually.of_forall
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · let ψ := positionShiftMap surface μ F (δ * ‖z‖) z.arg
      have hp : MeasurePreserving ψ μ.liouville μ.liouville :=
        positionShiftMap_measurePreserving surface μ F _ _
      have hshift : positionShift surface μ F (δ * ‖z‖) z.arg a ∈
          supportedL2 μ.liouville S := by
        change ∀ᵐ q ∂μ.liouville, q ∉ S → positionShift surface μ F (δ * ‖z‖) z.arg a q = 0
        filter_upwards [positionShift_coe_ae surface μ F (δ * ‖z‖) z.arg a,
          hp.quasiMeasurePreserving.tendsto_ae ha] with q hq hqa hnot
        change coneClearance surface (ψ q) ≤ c → a (ψ q) = 0 at hqa
        rw [hq]
        apply hqa
        have hinit : coneClearance surface q ≤ c - |δ| := le_of_not_gt hnot
        have hd := (Metric.lipschitz_infDist_pt (↑sing : Set X)).dist_le_mul
          (phaseProj surface (ψ q)) (phaseProj surface q)
        simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hd
        have hdist := positionShiftMap_base_dist_le surface μ F (δ * ‖z‖) z.arg q
        have hstep : |δ * ‖z‖| ≤ |δ| := by
          rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
          exact mul_le_of_le_one_right (abs_nonneg _) hz
        have hb : coneClearance surface (ψ q) - coneClearance surface q ≤ |δ| :=
          (le_abs_self _).trans (hd.trans (hdist.trans hstep))
        linarith
      exact ((supportedL2 μ.liouville S).restrictScalars ℝ).smul_mem _ hshift
    · rw [hunit z (lt_of_not_ge hz), zero_smul]
      exact (supportedL2 μ.liouville S).zero_mem
  change ∀ᵐ q ∂μ.liouville, q ∉ S → positionKernelAverage surface μ F k δ a q = 0 at havg
  exact havg.mono (fun q hq hle => hq (not_lt.mpr hle))

/-- Polar and Cartesian formulas coincide in the input phase frame. -/
theorem positionShift_polar_eq (δ : ℝ) (θ : Direction) (z : Plane) :
    (δ * ‖z‖) • directionVector (θ + (z.arg : Direction)) =
      δ • (directionVector θ * z) := by
  have hv : directionVector (θ + (z.arg : Direction)) =
      directionVector θ * Complex.exp (z.arg * Complex.I) := by
    simp only [directionVector, Real.Angle.toCircle_add, Real.Angle.toCircle_coe,
      Circle.coe_mul, Circle.coe_exp]
  rw [hv, ← smul_smul]
  congr 1
  rw [Complex.real_smul, mul_left_comm, Complex.norm_mul_exp_arg_mul_I]

/-- Exact Cartesian position translation by the polar-flow construction in
any actual chart that contains the relevant ambient ball. -/
theorem positionShiftMap_cartesian_chart
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (e : DirectionChart (RegularPart X sing))
    (p : RegularPart X sing) (hp : p ∈ e.val.source) (θ : Direction)
    (δ ρ : ℝ) (z : Plane) (hρ : |δ * ‖z‖| < ρ)
    (hball : ∀ x : RegularPart X sing, x.val ∈ Metric.ball p.val ρ → x ∈ e.val.source)
    (hg : directionMk surface.regularFlat e p hp (θ + (z.arg : Direction)) ∈ F.good) :
    let y := e.val p + δ • (directionVector θ * z)
    ∃ hy : y ∈ e.val.target,
      positionShiftMap surface μ F (δ * ‖z‖) z.arg
        (directionMk surface.regularFlat e p hp θ) =
        directionMk surface.regularFlat e (e.val.symm y) (e.val.map_target hy) θ := by
  simpa only [positionShift_polar_eq] using
    (positionShiftMap_chart surface μ F e p hp θ (δ * ‖z‖) z.arg ρ hρ hball hg)

#print axioms positionShiftMap_cartesian_chart
#print axioms positionShift_coe_ae
#print axioms positionKernelAverage_clearance
#print axioms positionShiftMap_chart
end Q32.FlatSurface.FourierParallel
