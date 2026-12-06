import Q32ConeRadialGeodesics
import Q32ConeBankExact
import Q32ConeMetricLocalization

noncomputable section
open Set
namespace Q32Legacy

abbrev Q32ConeClosedHalfBall (β R : ℝ) :=
  {z : ConeRaw (2*β) // z ∈ coneWedgeSet β ∧ (coneRawRadius z : ℝ) < R}

@[simp] theorem q32_coneReflection_radius {a : ℝ} (x : ConeRaw a) :
    coneRawRadius (q32_coneReflection x) = coneRawRadius x := by
  refine Quotient.inductionOn x ?_
  rintro ⟨r,θ⟩
  rfl

theorem q32_coneReflection_bank_fixed (β : ℝ) {z : ConeRaw (2*β)}
    (hz : z ∈ q32ConeBanks β) : q32_coneReflection z = z := by
  obtain ⟨r,h | h⟩ := hz
  · rw [h,q32_coneReflection_mk,neg_zero]
  · have hβangle : -(β : AddCircle (2*β)) = (β : AddCircle (2*β)) := by
      apply (neg_eq_iff_add_eq_zero).2
      change ((β+β : ℝ) : AddCircle (2*β)) = 0
      rw [show β+β = 2*β by ring,AddCircle.coe_period]
    rw [h,q32_coneReflection_mk,hβangle]

theorem q32_halfBall_radius_eq_centerDistance {X : Type*} [MetricSpace X]
    {β R : ℝ} [Fact (0 < 2*β)] {p : X} (hR : 0 < R)
    (f : Metric.ball p R ≃ᵢ Q32ConeClosedHalfBall β R)
    (hcenter : (f ⟨p,Metric.mem_ball_self hR⟩).val = coneRawVertex (2*β))
    (u : Metric.ball p R) :
    (coneRawRadius (f u).val : ℝ) = dist u.val p := by
  have h := f.isometry.dist_eq u ⟨p,Metric.mem_ball_self hR⟩
  change dist (f u).val (f ⟨p,Metric.mem_ball_self hR⟩).val = dist u.val p at h
  rw [hcenter,coneRaw_dist_eq,coneRawDist_vertex] at h
  exact h

/-- For a single lifted *intrinsic* half-ball, the mixed distance of the
true glue equals the cone chord or apex route. Other boundary sheets
outside the half-ball cannot shorten this distance. -/
theorem q32_halfBall_mixed_inf {X : Type*} [MetricSpace X] (S : Set X) [Nonempty S]
    {β R r : ℝ} (hβ : 0 < β) [Fact (0 < 2*β)]
    {p : X} (hR : 0 < R) (hr : 2*r ≤ R)
    (f : Metric.ball p R ≃ᵢ Q32ConeClosedHalfBall β R)
    (hcenter : (f ⟨p,Metric.mem_ball_self hR⟩).val = coneRawVertex (2*β))
    (hbank : ∀ u : Metric.ball p R, u.val ∈ S ↔ (f u).val ∈ q32ConeBanks β)
    (x y : X) (hx : dist x p < r) (hy : dist y p < r) :
    let u : Metric.ball p R := ⟨x, by exact (hx.trans_le (by linarith))⟩
    let v : Metric.ball p R := ⟨y, by exact (hy.trans_le (by linarith))⟩
    (⨅ b : S, dist x b + dist y b) = dist (f u).val (q32_coneReflection (f v).val) := by
  dsimp only
  let u : Metric.ball p R := ⟨x,hx.trans_le (by linarith)⟩
  let v : Metric.ball p R := ⟨y,hy.trans_le (by linarith)⟩
  let a := (f u).val
  let c := (f v).val
  let D := dist a (q32_coneReflection c)
  change (⨅ b : S, dist x b + dist y b) = D
  have hrU : (coneRawRadius a : ℝ) = dist x p := q32_halfBall_radius_eq_centerDistance hR f hcenter u
  have hrV : (coneRawRadius c : ℝ) = dist y p := q32_halfBall_radius_eq_centerDistance hR f hcenter v
  have hcenterCost : D ≤ dist x p + dist y p := by
    have h := dist_triangle a (coneRawVertex (2*β)) (q32_coneReflection c)
    rw [coneRaw_dist_eq a (coneRawVertex _),coneRawDist_vertex,
      coneRaw_dist_eq (coneRawVertex _) _,coneRawVertex_dist,
      q32_coneReflection_radius,hrU,hrV] at h
    exact h
  have hfix (b : Metric.ball p R) (hb : b.val ∈ S) :
      q32_coneReflection (f b).val = (f b).val :=
    q32_coneReflection_bank_fixed β ((hbank b).mp hb)
  have hcost (b : Metric.ball p R) (hb : b.val ∈ S) :
      dist x b.val + dist y b.val = dist a (f b).val + dist (q32_coneReflection c) (f b).val := by
    have h1 := f.isometry.dist_eq u b
    have h2 := f.isometry.dist_eq v b
    change dist a (f b).val = dist x b.val at h1
    change dist c (f b).val = dist y b.val at h2
    have h3 := q32_coneReflection_isometry.dist_eq c (f b).val
    rw [hfix b hb] at h3
    rw [h1,h3,h2]
  have hnear (b : S) (hb : dist b.val p < R) : D ≤ dist x b.val + dist y b.val := by
    let b₀ : Metric.ball p R := ⟨b.val,hb⟩
    rw [hcost b₀ b.property]
    simpa only [dist_comm (f b₀).val (q32_coneReflection c)] using
      dist_triangle a (f b₀).val (q32_coneReflection c)
  have hmin : ∃ b : S, dist x b.val + dist y b.val = D := by
    have ha : a ∈ coneWedgeSet β := (f u).property.1
    have hc : q32_coneReflection c ∈ q32_coneReflection '' coneWedgeSet β :=
      ⟨c,(f v).property.1,rfl⟩
    obtain ⟨w,hw,hwdist,hwr⟩ := q32_cone_hinge_in_radius β hβ a (q32_coneReflection c) ha hc
    have hwr' : (coneRawRadius w : ℝ) < R := by
      rw [q32_coneReflection_radius,hrU,hrV] at hwr
      exact hwr.trans_lt (max_lt (hx.trans_le (by linarith)) (hy.trans_le (by linarith)))
    let w₀ : Q32ConeClosedHalfBall β R := ⟨w,hw.1,hwr'⟩
    let b₀ := f.symm w₀
    have hb : f b₀ = w₀ := f.apply_symm_apply _
    have hB : b₀.val ∈ S := (hbank b₀).mpr (by
      rw [hb]
      exact (q32_coneWedge_inter_reflection_eq_banks β hβ) ▸ hw)
    refine ⟨⟨b₀.val,hB⟩,?_⟩
    change dist x b₀.val + dist y b₀.val = D
    rw [hcost b₀ hB,hb]
    exact hwdist
  exact q32_mixed_inf_within_physical_radius S id LipschitzWith.id p x y R r D
    hx hy hr hcenterCost hnear hmin

#print axioms q32_halfBall_mixed_inf
end Q32Legacy
