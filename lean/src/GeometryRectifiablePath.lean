import GeometryPathLength
import GeometryPolygonal
import GeometryFiniteVacancy

/-! Finite polygonal chains give genuine finite-length paths. -/

open Set
open scoped BigOperators ENNReal

namespace Q32Legacy

noncomputable section

private theorem vertices_exists_path {U : Set ℂ} (n : ℕ)
    (v : Fin (n + 1) → ℂ) (hv : ∀ i, v i ∈ U)
    (hseg : ∀ i : Fin n, segment ℝ (v i.castSucc) (v i.succ) ⊆ U) :
    ∃ γ : Path (v 0) (v (Fin.last n)),
      Set.range γ ⊆ U ∧
      Q32Legacy.pathELength γ = ∑ i : Fin n, edist (v i.castSucc) (v i.succ) := by
  induction n with
  | zero =>
      refine ⟨Path.refl (v 0), ?_, ?_⟩
      · rintro z ⟨t, ht⟩
        change v 0 = z at ht
        rw [← ht]
        exact hv 0
      · simp [pathELength_refl]
  | succ n ih =>
      let w : Fin (n + 1) → ℂ := fun i => v i.succ
      have hw : ∀ i, w i ∈ U := fun i => hv i.succ
      have hs : ∀ i : Fin n, segment ℝ (w i.castSucc) (w i.succ) ⊆ U := by
        intro i
        simpa [w] using hseg i.succ
      obtain ⟨η, hηU, hηlen⟩ := ih w hw hs
      have he : v (Fin.last (n + 1)) = w (Fin.last n) := by
        dsimp [w]
      let η' := η.cast rfl he
      let γ := (Path.segment (v 0) (w 0)).trans η'
      refine ⟨γ, ?_, ?_⟩
      · dsimp [γ]
        rw [Path.trans_range, Path.cast_coe, Path.range_segment]
        apply Set.union_subset
        · simpa [w] using hseg 0
        · exact hηU
      · dsimp [γ]
        rw [pathELength_trans, pathELength_segment]
        have hc : pathELength η' = pathELength η := by rfl
        rw [hc, hηlen, Fin.sum_univ_succ]
        simp [w]

theorem PolygonalJoinedIn.exists_rectifiablePath {U : Set ℂ} {x y : ℂ}
    (h : PolygonalJoinedIn U x y) :
    ∃ γ : Path x y, Set.range γ ⊆ U ∧ pathELength γ < ⊤ := by
  obtain ⟨n, v, hx, hy, hv, hs⟩ := h
  obtain ⟨γ, hγU, hγlen⟩ := vertices_exists_path n v hv hs
  refine ⟨γ.cast hx.symm hy.symm, ?_, ?_⟩
  · simpa only [Path.cast_coe] using hγU
  · change pathELength γ < ⊤
    rw [hγlen]
    exact ENNReal.sum_lt_top.mpr (fun i _ => edist_lt_top _ _)

theorem open_connected_exists_rectifiablePath {U : Set ℂ}
    (hU : IsOpen U) (hconn : IsConnected U) {x y : ℂ}
    (hx : x ∈ U) (hy : y ∈ U) :
    ∃ γ : Path x y, Set.range γ ⊆ U ∧ pathELength γ < ⊤ :=
  (open_connected_polygonalJoinedIn hU hconn hx hy).exists_rectifiablePath

end

end Q32Legacy

namespace Q32Legacy.MirrorEnvironment

theorem finite_sameComponent_exists_rectifiablePath
    (E : Q32Legacy.MirrorEnvironment) [Finite E.Index] {z x y : Q32Legacy.Plane}
    (hz : z ∈ E.vacant)
    (hx : x ∈ Q32Legacy.vacantComponent E z) (hy : y ∈ Q32Legacy.vacantComponent E z) :
    ∃ γ : Path x y, Set.range γ ⊆ Q32Legacy.vacantComponent E z ∧ Q32Legacy.pathELength γ < ⊤ :=
  Q32Legacy.open_connected_exists_rectifiablePath (E.finite_vacantComponent_isOpen z)
    (Q32Legacy.vacantComponent_connected hz) hx hy

end Q32Legacy.MirrorEnvironment

#print axioms Q32Legacy.vertices_exists_path
#print axioms Q32Legacy.PolygonalJoinedIn.exists_rectifiablePath
#print axioms Q32Legacy.open_connected_exists_rectifiablePath
#print axioms Q32Legacy.MirrorEnvironment.finite_sameComponent_exists_rectifiablePath
