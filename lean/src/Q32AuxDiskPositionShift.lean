import Q32AuxDiskFlow
import FourierParallelPositionLocal

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace Q32.FlatSurface.FourierParallel

theorem fiberRotate_auxMk {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (h : OrientedFlatAtlas M) (c : AuxFlatChart M)
    (p : c.val.source) (θ β : Direction) :
    fiberRotate h β (auxDirectionMk h c p θ) = auxDirectionMk h c p (θ + β) := by
  simp only [auxDirectionMk, fiberRotate_mk]
  congr 1
  abel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem regularFlow_auxChart_mem_of_ball
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (e : AuxFlatChart (RegularPart X sing))
    (q : RegularPhase surface) (T ρ : ℝ) (hT : T < ρ)
    (hball : ∀ p : RegularPart X sing, p.val ∈ Metric.ball (phaseProj surface q) ρ →
      p ∈ e.val.source) :
    ∀ t ∈ Icc (-T) T, directionProj surface.regularFlat (F.map t q) ∈ e.val.source := by
  intro t ht
  apply hball
  have hd := (regularFlow_phaseProj_lipschitz surface μ F q).dist_le_mul t 0
  simp only [F.zero, NNReal.coe_one, one_mul, Real.dist_eq, sub_zero] at hd
  exact Metric.mem_ball.mpr <| hd.trans_lt <| (abs_le.mpr ht).trans_lt hT

theorem positionShiftMap_auxChart
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (e : AuxFlatChart (RegularPart X sing))
    (p : RegularPart X sing) (hp : p ∈ e.val.source) (θ : Direction)
    (t β ρ : ℝ) (hρ : |t| < ρ)
    (hball : ∀ x : RegularPart X sing, x.val ∈ Metric.ball p.val ρ → x ∈ e.val.source)
    (hg : auxDirectionMk surface.regularFlat e ⟨p,hp⟩ (θ + (β : Direction)) ∈ F.good) :
    let y := e.val p + t • directionVector (θ + (β : Direction))
    ∃ hy : y ∈ e.val.target,
      positionShiftMap surface μ F t β (auxDirectionMk surface.regularFlat e ⟨p,hp⟩ θ) =
        auxDirectionMk surface.regularFlat e ⟨e.val.symm y,e.val.map_target hy⟩ θ := by
  let q := auxDirectionMk surface.regularFlat e ⟨p,hp⟩ (θ + (β : Direction))
  have hball' : ∀ x : RegularPart X sing, x.val ∈ Metric.ball (phaseProj surface q) ρ →
      x ∈ e.val.source := by simpa only [q, phaseProj, auxDirectionMk_proj] using hball
  have hc := regularFlow_auxChart_mem_of_ball surface μ F e q |t| ρ hρ hball'
  have hz : (0 : ℝ) ∈ Icc (-|t|) |t| := ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩
  have ht : t ∈ Icc (-|t|) |t| := abs_le.mp le_rfl
  let c (s : ℝ) (hs : s ∈ Icc (-|t|) |t|) :=
    auxDirectionEquiv surface.regularFlat e ⟨F.map s q, hc s hs⟩
  have h0 : c 0 hz = (⟨p, hp⟩, θ + (β : Direction)) := by
    have hsub : (⟨F.map 0 q, hc 0 hz⟩ :
        {z : RegularPhase surface // directionProj surface.regularFlat z ∈ e.val.source}) =
          ⟨q, hp⟩ := Subtype.ext (F.zero q)
    unfold c
    rw [hsub]
    exact auxDirectionEquiv_mk surface.regularFlat e ⟨p,hp⟩ _
  have hstraight := auxDisk_straight_on_Icc surface μ F e q hg
    |t| (abs_nonneg t) hc t ht
  change (c t ht).2 = (c 0 hz).2 ∧
    e.val (c t ht).1 = e.val (c 0 hz).1 + t • directionVector (c 0 hz).2 at hstraight
  rw [h0] at hstraight
  obtain ⟨hθ, he⟩ := hstraight
  let y := e.val p + t • directionVector (θ + (β : Direction))
  change e.val (c t ht).1 = y at he
  have hy : y ∈ e.val.target := he ▸ e.val.map_source (c t ht).1.property
  refine ⟨hy, ?_⟩
  have hre : auxDirectionMk surface.regularFlat e (c t ht).1 (c t ht).2 = F.map t q :=
    congrArg Subtype.val ((auxDirectionEquiv surface.regularFlat e).symm_apply_apply
      ⟨F.map t q, hc t ht⟩)
  have hbase : ((c t ht).1 : RegularPart X sing) = e.val.symm y :=
    (e.val.left_inv (c t ht).1.property).symm.trans (congrArg e.val.symm he)
  unfold positionShiftMap
  rw [fiberRotate_auxMk]
  change fiberRotate surface.regularFlat ((-β : ℝ) : Direction) (F.map t q) = _
  rw [← hre, fiberRotate_auxMk, hθ, Real.Angle.coe_neg, add_neg_cancel_right]
  congr 1
  exact Subtype.ext hbase

theorem positionShiftMap_cartesian_auxChart
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (e : AuxFlatChart (RegularPart X sing))
    (p : RegularPart X sing) (hp : p ∈ e.val.source) (θ : Direction)
    (δ ρ : ℝ) (z : Plane) (hρ : |δ * ‖z‖| < ρ)
    (hball : ∀ x : RegularPart X sing, x.val ∈ Metric.ball p.val ρ → x ∈ e.val.source)
    (hg : auxDirectionMk surface.regularFlat e ⟨p,hp⟩ (θ + (z.arg : Direction)) ∈ F.good) :
    let y := e.val p + δ • (directionVector θ * z)
    ∃ hy : y ∈ e.val.target,
      positionShiftMap surface μ F (δ * ‖z‖) z.arg
        (auxDirectionMk surface.regularFlat e ⟨p,hp⟩ θ) =
        auxDirectionMk surface.regularFlat e ⟨e.val.symm y,e.val.map_target hy⟩ θ := by
  simpa only [positionShift_polar_eq] using
    (positionShiftMap_auxChart surface μ F e p hp θ (δ * ‖z‖) z.arg ρ hρ hball hg)

#print axioms positionShiftMap_auxChart
#print axioms positionShiftMap_cartesian_auxChart
end Q32.FlatSurface.FourierParallel
