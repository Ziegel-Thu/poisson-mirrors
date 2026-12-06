import ChartOrbitPointwise
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace Q32.FlatSurface.FourierParallel

private theorem lipschitz_one_of_centered {X : Type*} [MetricSpace X]
    (f : ℝ → X) (hc : Continuous f)
    (hlocal : ∀ a, ∃ ε > 0, ∀ b, dist b a < ε → dist (f b) (f a) ≤ dist b a) :
    LipschitzWith 1 f := by
  have hordered (a b : ℝ) (hab : a ≤ b) : dist (f a) (f b) ≤ b - a := by
    let S := {t : ℝ | dist (f a) (f t) ≤ t - a}
    have hS : IsClosed S := isClosed_le (continuous_const.dist hc)
      (continuous_id.sub continuous_const)
    have ha : a ∈ S := by simp [S]
    have hb : b ∈ S := (hS.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin ha
      (fun x hx => by
        obtain ⟨ε, hε, hεbound⟩ := hlocal x
        have hxS : dist (f a) (f x) ≤ x - a := hx.1
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hε),
          self_mem_nhdsWithin] with y hy hyx
        have hly := hεbound y (Metric.mem_ball.mp hy)
        have hyx' : x ≤ y := le_of_lt hyx
        change dist (f a) (f y) ≤ y - a
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx')] at hly
        have htri := dist_triangle (f a) (f x) (f y)
        rw [dist_comm (f x) (f y)] at htri
        linarith) ⟨hab, le_rfl⟩
    exact hb
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [NNReal.coe_one, one_mul]
  rw [Real.dist_eq]
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hordered a b h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h), dist_comm]
    exact hordered b a h

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The completed base orbit is one-Lipschitz, including stationary states on
the exceptional set. No geodesic property across chart boundaries is assumed. -/
theorem regularFlow_phaseProj_lipschitz
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (q : RegularPhase surface) :
    LipschitzWith 1 (fun t : ℝ => phaseProj surface (F.map t q)) := by
  by_cases hq : q ∈ F.good
  · have hnear (z : RegularPhase surface) (hz : z ∈ F.good) :
        ∃ ε > 0, ∀ t, dist t 0 < ε →
          dist (phaseProj surface (F.map t z)) (phaseProj surface z) ≤ dist t 0 := by
      let p := directionProj surface.regularFlat z
      let e : DirectionChart (RegularPart X sing) := ⟨chartAt Plane p, chart_mem_atlas Plane p⟩
      have hp : p ∈ e.val.source := mem_chart_source Plane p
      let w := directionLocalEquiv surface.regularFlat e ⟨z, hp⟩
      have hrep : directionMk surface.regularFlat e w.1 w.1.property w.2 = z :=
        congrArg Subtype.val ((directionLocalEquiv surface.regularFlat e).symm_apply_apply ⟨z, hp⟩)
      obtain ⟨U, hU, hwU, _, hIso⟩ :=
        surface.regular_local_metric e.val e.property w.1 w.1.property
      obtain ⟨ε, hε, hs⟩ := F.local_straight e w.1 w.1.property w.2 (hrep.symm ▸ hz)
      have hevt : ∀ᶠ t in 𝓝 (0 : ℝ), directionProj surface.regularFlat (F.map t z) ∈ U := by
        apply (good_flow_base_continuousAt_zero surface μ F z hz).eventually
        apply hU.mem_nhds
        simpa only [F.zero, ← hrep, directionProj_mk] using hwU
      obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff.mp hevt
      refine ⟨min ε η, lt_min hε hη, fun t ht => ?_⟩
      have ht' : |t| < ε := by simpa [Real.dist_eq] using (lt_min_iff.mp ht).1
      have htU := hηb (lt_min_iff.mp ht).2
      obtain ⟨p', hp', horb, hcoord⟩ := hs t ht'
      rw [← hrep, horb, directionProj_mk] at htU
      rw [← hrep, horb]
      simp only [phaseProj, directionProj_mk]
      change dist (⟨p', htU⟩ : U) (⟨w.1, hwU⟩ : U) ≤ _
      rw [← hIso.dist_eq, hcoord, dist_eq_norm, add_sub_cancel_left, norm_smul,
        norm_directionVector, mul_one]
      simp
    have hcenter (a : ℝ) : ∃ ε > 0, ∀ b, dist b a < ε →
        dist (phaseProj surface (F.map b q)) (phaseProj surface (F.map a q)) ≤ dist b a := by
      obtain ⟨ε, hε, hb⟩ := hnear (F.map a q) ((F.good_invariant a q).mp hq)
      refine ⟨ε, hε, fun b hba => ?_⟩
      have hdist : dist (b - a) 0 = dist b a := by simp [Real.dist_eq]
      simpa only [hdist, ← F.add, sub_add_cancel] using hb (b - a) (hdist.symm ▸ hba)
    refine lipschitz_one_of_centered _ (continuous_iff_continuousAt.mpr ?_) hcenter
    intro a
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hcenter a
    exact ⟨min ε δ, lt_min hε hδ, fun b hb => lt_of_le_of_lt
      (hd b (lt_min_iff.mp hb).2) (lt_min_iff.mp hb).1⟩
  · simpa only [F.bad_fixed _ _ hq] using
      ((LipschitzWith.const (α := ℝ) (phaseProj surface q)).weaken (by norm_num : (0 : ℝ≥0) ≤ 1))

#print axioms regularFlow_phaseProj_lipschitz
end Q32.FlatSurface.FourierParallel
