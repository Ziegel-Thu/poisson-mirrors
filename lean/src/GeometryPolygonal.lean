import Q32Mathlib

open Set
open scoped SetRel

namespace Q32Legacy

def PolygonalJoinedIn (U : Set ℂ) (x y : ℂ) : Prop :=
  ∃ (n : ℕ) (v : Fin (n + 1) → ℂ),
    v 0 = x ∧ v (Fin.last n) = y ∧
    (∀ i, v i ∈ U) ∧
    ∀ i : Fin n, segment ℝ (v i.castSucc) (v i.succ) ⊆ U

-- RelSeries is a genuinely finite series, with vertices in the subtype U.
private def edge (U : Set ℂ) : SetRel U U :=
  {ab | segment ℝ (ab.1 : ℂ) (ab.2 : ℂ) ⊆ U}

private def reachable (U : Set ℂ) (x y : ℂ) : Prop :=
  ∃ p : RelSeries (edge U), (p.head : ℂ) = x ∧ (p.last : ℂ) = y

private theorem reachable_self {U : Set ℂ} {x : ℂ} (hx : x ∈ U) : reachable U x x := by
  refine ⟨RelSeries.singleton (edge U) ⟨x, hx⟩, ?_, ?_⟩ <;> simp

private theorem reachable_mem {U : Set ℂ} {x y : ℂ} (h : reachable U x y) : y ∈ U := by
  obtain ⟨p, _, hp⟩ := h
  rw [← hp]
  exact p.last.property

private theorem reachable_snoc {U : Set ℂ} {x y z : ℂ}
    (h : reachable U x y) (hz : z ∈ U) (hs : segment ℝ y z ⊆ U) :
    reachable U x z := by
  obtain ⟨p, hp, hq⟩ := h
  have hstep : p.last ~[edge U] (⟨z, hz⟩ : U) := by
    change segment ℝ (p.last : ℂ) z ⊆ U
    simpa only [hq] using hs
  refine ⟨p.snoc ⟨z, hz⟩ hstep, ?_, ?_⟩
  · simpa using hp
  · simp

private theorem isOpen_reachable {U : Set ℂ} (hU : IsOpen U) (x : ℂ) :
    IsOpen {y | reachable U x y} := by
  apply Metric.isOpen_iff.mpr
  intro y hy
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU y (reachable_mem hy)
  refine ⟨r, hr, ?_⟩
  intro z hz
  have hs : segment ℝ y z ⊆ U :=
    ((convex_ball y r).segment_subset (Metric.mem_ball_self hr) hz).trans hrU
  exact reachable_snoc hy (hrU hz) hs

private theorem isOpen_unreachable {U : Set ℂ} (hU : IsOpen U) (x : ℂ) :
    IsOpen {y | y ∈ U ∧ ¬ reachable U x y} := by
  apply Metric.isOpen_iff.mpr
  intro y hy
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU y hy.1
  refine ⟨r, hr, ?_⟩
  intro z hz
  refine ⟨hrU hz, ?_⟩
  intro hzreach
  apply hy.2
  have hs : segment ℝ z y ⊆ U :=
    ((convex_ball y r).segment_subset hz (Metric.mem_ball_self hr)).trans hrU
  exact reachable_snoc hzreach hy.1 hs

private theorem reachable_to_polygonal {U : Set ℂ} {x y : ℂ} (h : reachable U x y) :
    PolygonalJoinedIn U x y := by
  obtain ⟨p, hp, hq⟩ := h
  refine ⟨p.length, fun i => (p i : ℂ), ?_, ?_, ?_, ?_⟩
  · exact hp
  · exact hq
  · intro i
    exact (p i).property
  · intro i
    exact p.step i

theorem open_connected_polygonalJoinedIn {U : Set ℂ}
    (hU : IsOpen U) (hconn : IsConnected U) {x y : ℂ}
    (hx : x ∈ U) (hy : y ∈ U) : PolygonalJoinedIn U x y := by
  apply reachable_to_polygonal
  let A : Set ℂ := {z | reachable U x z}
  let B : Set ℂ := {z | z ∈ U ∧ ¬ reachable U x z}
  have hA : IsOpen A := isOpen_reachable hU x
  have hB : IsOpen B := isOpen_unreachable hU x
  have hd : Disjoint A B := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    exact hzB.2 hzA
  have hcover : U ⊆ A ∪ B := by
    intro z hz
    by_cases h : reachable U x z
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  have hint : (U ∩ A).Nonempty := ⟨x, hx, reachable_self hx⟩
  exact hconn.isPreconnected.subset_left_of_subset_union hA hB hd hcover hint hy

#print axioms Q32Legacy.PolygonalJoinedIn
#print axioms Q32Legacy.open_connected_polygonalJoinedIn

end Q32Legacy
