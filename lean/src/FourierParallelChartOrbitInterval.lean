import FourierParallelOrbitMetric
import FourierParallelFiberRotation
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Extend the supplied straight germ to a full interval that stays in one
actual flat chart. The angle and spatial intercept are locally constant
there, and an interval is connected. -/
theorem regularFlow_chart_straight_on_Icc
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (e : DirectionChart (RegularPart X sing))
    (q : RegularPhase surface) (hq : q ∈ F.good)
    (T : ℝ) (hT : 0 ≤ T)
    (hchart : ∀ t ∈ Icc (-T) T,
      directionProj surface.regularFlat (F.map t q) ∈ e.val.source) :
    ∀ t (ht : t ∈ Icc (-T) T),
      let z0 := directionLocalEquiv surface.regularFlat e
        ⟨F.map 0 q, hchart 0 ⟨neg_nonpos.mpr hT, hT⟩⟩
      let zt := directionLocalEquiv surface.regularFlat e ⟨F.map t q, hchart t ht⟩
      zt.2 = z0.2 ∧ e.val zt.1 = e.val z0.1 + t • directionVector z0.2 := by
  let I := Icc (-T) T
  let C (t : I) := directionLocalEquiv surface.regularFlat e
    ⟨F.map t.val q, hchart t.val t.property⟩
  have hrep (t : I) : directionMk surface.regularFlat e (C t).1
      (C t).1.property (C t).2 = F.map t.val q :=
    congrArg Subtype.val ((directionLocalEquiv surface.regularFlat e).symm_apply_apply
      ⟨F.map t.val q, hchart t.val t.property⟩)
  let A (t : I) : Plane × Direction :=
    (e.val (C t).1 - t.val • directionVector (C t).2, (C t).2)
  have hA : IsLocallyConstant A := by
    apply ((IsLocallyConstant.tfae A).out 1 0).mp
    intro u
    have hu : F.map u.val q ∈ F.good := (F.good_invariant u.val q).mp hq
    obtain ⟨ε, hε, hs⟩ := F.local_straight e (C u).1 (C u).1.property (C u).2
      ((hrep u).symm ▸ hu)
    have hm : ∀ᶠ v : I in 𝓝 u, |v.val - u.val| < ε := by
      have hv : Continuous (fun v : I => |v.val - u.val|) :=
        (continuous_subtype_val.sub continuous_const).abs
      exact hv.continuousAt.eventually_lt continuousAt_const (by simpa)
    filter_upwards [hm] with v hv
    obtain ⟨p, hp, horb, hcoord⟩ := hs (v.val - u.val) hv
    rw [hrep u, ← F.add, sub_add_cancel] at horb
    have hx : C v = (⟨p, hp⟩, (C u).2) := by
      unfold C
      have hsub : (⟨F.map v.val q, hchart v.val v.property⟩ :
          {z : RegularPhase surface // directionProj surface.regularFlat z ∈ e.val.source}) =
          ⟨directionMk surface.regularFlat e p hp (C u).2, by simpa using hp⟩ :=
        Subtype.ext horb
      rw [hsub, directionLocalEquiv_mk]
    dsimp only [A]
    rw [hx]
    congr 1
    change e.val p - v.val • directionVector (C u).2 =
      e.val (C u).1 - u.val • directionVector (C u).2
    rw [hcoord, sub_smul]
    abel
  letI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let o : I := ⟨0, ⟨neg_nonpos.mpr hT, hT⟩⟩
  intro t ht
  let v : I := ⟨t, ht⟩
  have hsame := hA.apply_eq_of_preconnectedSpace v o
  have hθ : (C v).2 = (C o).2 := congrArg (fun w : Plane × Direction => w.2) hsame
  have hx := congrArg (fun w : Plane × Direction => w.1) hsame
  change e.val (C v).1 - t • directionVector (C v).2 =
    e.val (C o).1 - (0 : ℝ) • directionVector (C o).2 at hx
  simp only [zero_smul, sub_zero, hθ] at hx
  exact ⟨hθ, sub_eq_iff_eq_add.mp hx⟩

/-- An ambient ball contained in a chart guarantees the full chart itinerary,
using the previously verified distance traveled by the actual flow. -/
theorem regularFlow_chart_mem_of_ball
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (e : DirectionChart (RegularPart X sing))
    (q : RegularPhase surface) (T ρ : ℝ) (hT : T < ρ)
    (hball : ∀ p : RegularPart X sing, p.val ∈ Metric.ball (phaseProj surface q) ρ →
      p ∈ e.val.source) :
    ∀ t ∈ Icc (-T) T, directionProj surface.regularFlat (F.map t q) ∈ e.val.source := by
  intro t ht
  apply hball
  have hd := (regularFlow_phaseProj_lipschitz surface μ F q).dist_le_mul t 0
  simp only [F.zero, NNReal.coe_one, one_mul, Real.dist_eq, sub_zero] at hd
  exact Metric.mem_ball.mpr <| hd.trans_lt <| (abs_le.mpr ht).trans_lt hT

#print axioms regularFlow_chart_straight_on_Icc
#print axioms regularFlow_chart_mem_of_ball
end Q32.FlatSurface.FourierParallel
