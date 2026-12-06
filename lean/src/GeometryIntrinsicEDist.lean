import GeometryRectifiablePath

/-! Intrinsic extended distance defined using all ambient paths in a set. -/

open Set
open scoped ENNReal

namespace Q32Legacy

noncomputable section

/-- The infimum of the extended lengths of all ambient paths that stay in `U`. -/
noncomputable def intrinsicEDist (U : Set ℂ) (x y : U) : ℝ≥0∞ :=
  ⨅ γ : {γ : Path (x : ℂ) (y : ℂ) // Set.range γ ⊆ U}, pathELength γ.1

theorem intrinsicEDist_le_pathELength (U : Set ℂ) (x y : U)
    (γ : Path (x : ℂ) (y : ℂ)) (hγ : Set.range γ ⊆ U) :
    intrinsicEDist U x y ≤ pathELength γ := by
  unfold intrinsicEDist
  exact iInf_le (fun δ : {δ : Path (x : ℂ) (y : ℂ) // Set.range δ ⊆ U} =>
    pathELength δ.1) ⟨γ, hγ⟩

theorem edist_le_intrinsicEDist (U : Set ℂ) (x y : U) :
    edist (x : ℂ) (y : ℂ) ≤ intrinsicEDist U x y := by
  exact le_iInf fun γ => edist_le_pathELength γ.1

theorem intrinsicEDist_self (U : Set ℂ) (x : U) : intrinsicEDist U x x = 0 := by
  apply le_antisymm _ (zero_le)
  have hγ : Set.range (Path.refl (x : ℂ)) ⊆ U := by
    rintro z ⟨t, ht⟩
    change (x : ℂ) = z at ht
    rw [← ht]
    exact x.property
  simpa [pathELength_refl] using intrinsicEDist_le_pathELength U x x (Path.refl (x : ℂ)) hγ

theorem intrinsicEDist_comm (U : Set ℂ) (x y : U) :
    intrinsicEDist U x y = intrinsicEDist U y x := by
  have h (a b : U) : intrinsicEDist U a b ≤ intrinsicEDist U b a := by
    apply le_iInf
    intro γ
    have hγ : Set.range γ.1.symm ⊆ U := by
      simpa only [Path.symm_range] using γ.2
    simpa only [pathELength_symm] using
      intrinsicEDist_le_pathELength U a b γ.1.symm hγ
  exact le_antisymm (h x y) (h y x)

theorem intrinsicEDist_triangle (U : Set ℂ) (x y z : U) :
    intrinsicEDist U x z ≤ intrinsicEDist U x y + intrinsicEDist U y z := by
  apply ENNReal.le_iInf_add_iInf
  intro γ η
  have hγη : Set.range (γ.1.trans η.1) ⊆ U := by
    rw [Path.trans_range]
    exact Set.union_subset γ.2 η.2
  simpa only [pathELength_trans] using
    intrinsicEDist_le_pathELength U x z (γ.1.trans η.1) hγη

theorem intrinsicEDist_eq_zero_iff (U : Set ℂ) (x y : U) :
    intrinsicEDist U x y = 0 ↔ x = y := by
  constructor
  · intro h
    apply Subtype.ext
    apply edist_eq_zero.mp
    exact le_antisymm ((edist_le_intrinsicEDist U x y).trans (le_of_eq h)) (zero_le)
  · rintro rfl
    exact intrinsicEDist_self U x

theorem intrinsicEDist_lt_top {U : Set ℂ} (hU : IsOpen U) (hconn : IsConnected U)
    (x y : U) : intrinsicEDist U x y < ⊤ := by
  obtain ⟨γ, hγ, hlen⟩ := open_connected_exists_rectifiablePath hU hconn x.property y.property
  exact lt_of_le_of_lt (intrinsicEDist_le_pathELength U x y γ hγ) hlen

theorem intrinsicEDist_eq_top_of_no_path (U : Set ℂ) (x y : U)
    (h : ¬ ∃ γ : Path (x : ℂ) (y : ℂ), Set.range γ ⊆ U) :
    intrinsicEDist U x y = ⊤ := by
  apply top_unique
  apply le_iInf
  intro γ
  exact False.elim (h ⟨γ.1, γ.2⟩)

end

end Q32Legacy

#print axioms Q32Legacy.intrinsicEDist
#print axioms Q32Legacy.intrinsicEDist_le_pathELength
#print axioms Q32Legacy.edist_le_intrinsicEDist
#print axioms Q32Legacy.intrinsicEDist_self
#print axioms Q32Legacy.intrinsicEDist_comm
#print axioms Q32Legacy.intrinsicEDist_triangle
#print axioms Q32Legacy.intrinsicEDist_eq_zero_iff
#print axioms Q32Legacy.intrinsicEDist_lt_top
#print axioms Q32Legacy.intrinsicEDist_eq_top_of_no_path
