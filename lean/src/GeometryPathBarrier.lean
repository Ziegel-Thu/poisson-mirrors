import GeometryIntrinsicEDist

/-! Split-point variation and conditional radius barriers for genuine paths.

The barrier hypothesis below is explicit: no sector geometry is asserted here.
Path lengths and intrinsic distances remain extended nonnegative reals.
-/

open Set
open scoped ENNReal unitInterval

namespace Q32Legacy

noncomputable section

/-- Variation on the two intervals cut at `t` bounds the two endpoint distances. -/
theorem pathELength_split_lower {α : Type*} [PseudoEMetricSpace α]
    {x y : α} (γ : Path x y) (t : unitInterval) :
    edist x (γ t) + edist (γ t) y ≤ pathELength γ := by
  have ht₀ : (0 : unitInterval) ≤ t := zero_le
  have ht₁ : t ≤ (1 : unitInterval) := unitInterval.le_one'
  have hleft : edist x (γ t) ≤
      eVariationOn (fun s : unitInterval => γ s) (Set.Icc 0 t) := by
    simpa only [Path.source] using
      (eVariationOn.edist_le (fun s : unitInterval => γ s)
        (s := Set.Icc 0 t) (x := 0) (y := t) ⟨le_rfl, ht₀⟩ ⟨ht₀, le_rfl⟩)
  have hright : edist (γ t) y ≤
      eVariationOn (fun s : unitInterval => γ s) (Set.Icc t 1) := by
    simpa only [Path.target] using
      (eVariationOn.edist_le (fun s : unitInterval => γ s)
        (s := Set.Icc t 1) (x := t) (y := 1) ⟨le_rfl, ht₁⟩ ⟨ht₁, le_rfl⟩)
  have hsplit := eVariationOn.Icc_add_Icc (fun s : unitInterval => γ s)
    (s := Set.univ) (a := 0) (b := t) (c := 1) ht₀ ht₁ (Set.mem_univ t)
  simp only [Set.univ_inter, ← unitInterval.univ_eq_Icc] at hsplit
  exact (add_le_add hleft hright).trans (le_of_eq hsplit)

/-- Passing outside a radius forces the corresponding extended length lower bound. -/
theorem pathELength_radius_lower {x y : ℂ} (γ : Path x y)
    (c : ℂ) (R : ℝ) (t : unitInterval) (ht : R ≤ dist (γ t) c) :
    ENNReal.ofReal (2 * R - dist x c - dist y c) ≤ pathELength γ := by
  have hx := dist_triangle (γ t) x c
  have hy := dist_triangle (γ t) y c
  rw [dist_comm (γ t) x] at hx
  have hreal : 2 * R - dist x c - dist y c ≤ dist x (γ t) + dist (γ t) y := by
    linarith
  calc
    ENNReal.ofReal (2 * R - dist x c - dist y c) ≤
        ENNReal.ofReal (dist x (γ t) + dist (γ t) y) := ENNReal.ofReal_le_ofReal hreal
    _ = edist x (γ t) + edist (γ t) y := by
      rw [ENNReal.ofReal_add dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist]
    _ ≤ pathELength γ := pathELength_split_lower γ t

/-- A radius barrier for every admissible path gives an intrinsic-distance lower bound.
The assertion is valid also when there are no admissible paths. -/
theorem intrinsicEDist_radius_lower (U : Set ℂ) (x y : U) (c : ℂ) (R : ℝ)
    (hbarrier : ∀ γ : Path (x : ℂ) (y : ℂ), Set.range γ ⊆ U →
      ∃ t : unitInterval, R ≤ dist (γ t) c) :
    ENNReal.ofReal (2 * R - dist (x : ℂ) c - dist (y : ℂ) c) ≤
      intrinsicEDist U x y := by
  unfold intrinsicEDist
  apply le_iInf
  intro γ
  obtain ⟨t, ht⟩ := hbarrier γ.1 γ.2
  exact pathELength_radius_lower γ.1 c R t ht

end

end Q32Legacy

#print axioms Q32Legacy.pathELength_split_lower
#print axioms Q32Legacy.pathELength_radius_lower
#print axioms Q32Legacy.intrinsicEDist_radius_lower
