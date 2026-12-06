import Q32Mathlib

/-! Extended variation length for genuine continuous paths. -/

open Set Function
open scoped ENNReal unitInterval

namespace Q32Legacy

noncomputable section

/-- The extended length of a path, allowing infinite variation. -/
noncomputable def pathELength {α : Type*} [PseudoEMetricSpace α]
    {x y : α} (γ : Path x y) : ℝ≥0∞ :=
  eVariationOn (fun t : unitInterval => γ t) Set.univ

theorem edist_le_pathELength {α : Type*} [PseudoEMetricSpace α]
    {x y : α} (γ : Path x y) : edist x y ≤ pathELength γ := by
  simpa [pathELength] using
    (eVariationOn.edist_le (fun t : unitInterval => γ t)
      (Set.mem_univ (0 : unitInterval)) (Set.mem_univ (1 : unitInterval)))

theorem pathELength_refl {α : Type*} [PseudoEMetricSpace α] (x : α) :
    pathELength (Path.refl x) = 0 := by
  apply eVariationOn.constant_on
  simp

theorem pathELength_symm {α : Type*} [PseudoEMetricSpace α]
    {x y : α} (γ : Path x y) : pathELength γ.symm = pathELength γ := by
  change eVariationOn ((fun t : unitInterval => γ t) ∘ unitInterval.symm) Set.univ = _
  rw [eVariationOn.comp_eq_of_antitoneOn _ _
    (unitInterval.strictAnti_symm.antitone.antitoneOn Set.univ)]
  simp [pathELength, unitInterval.symm_bijective.surjective.range_eq]

private def half : unitInterval := ⟨1 / 2, by norm_num⟩

private def firstHalf (t : unitInterval) : unitInterval :=
  ⟨(t : ℝ) / 2, by have h₀ := t.property.1; have h₁ := t.property.2; constructor <;> linarith⟩

private def secondHalf (t : unitInterval) : unitInterval :=
  ⟨((t : ℝ) + 1) / 2, by have h₀ := t.property.1; have h₁ := t.property.2; constructor <;> linarith⟩

private theorem firstHalf_mono : Monotone firstHalf := by
  intro a b h
  change (a : ℝ) / 2 ≤ (b : ℝ) / 2
  exact div_le_div_of_nonneg_right h (by norm_num)

private theorem secondHalf_mono : Monotone secondHalf := by
  intro a b h
  change ((a : ℝ) + 1) / 2 ≤ ((b : ℝ) + 1) / 2
  change (a : ℝ) ≤ (b : ℝ) at h
  linarith

private theorem firstHalf_image : firstHalf '' Set.univ = Set.Icc 0 half := by
  ext t
  constructor
  · rintro ⟨s, _, rfl⟩
    change 0 ≤ (s : ℝ) / 2 ∧ (s : ℝ) / 2 ≤ 1 / 2
    have h₀ := s.property.1
    have h₁ := s.property.2
    constructor <;> linarith
  · intro ht
    have ht' : (0 : ℝ) ≤ t ∧ (t : ℝ) ≤ 1 / 2 := ht
    let s : unitInterval := ⟨2 * (t : ℝ), by constructor <;> linarith [ht'.1, ht'.2]⟩
    refine ⟨s, Set.mem_univ _, ?_⟩
    apply Subtype.ext
    dsimp [firstHalf, s]
    ring

private theorem secondHalf_image : secondHalf '' Set.univ = Set.Icc half 1 := by
  ext t
  constructor
  · rintro ⟨s, _, rfl⟩
    change (1 : ℝ) / 2 ≤ ((s : ℝ) + 1) / 2 ∧ ((s : ℝ) + 1) / 2 ≤ 1
    have h₀ := s.property.1
    have h₁ := s.property.2
    constructor <;> linarith
  · intro ht
    have ht' : (1 : ℝ) / 2 ≤ t ∧ (t : ℝ) ≤ 1 := ht
    let s : unitInterval := ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [ht'.1, ht'.2]⟩
    refine ⟨s, Set.mem_univ _, ?_⟩
    apply Subtype.ext
    dsimp [secondHalf, s]
    ring

private theorem trans_firstHalf {α : Type*} [PseudoEMetricSpace α] {x y z : α}
    (γ : Path x y) (η : Path y z) (t : unitInterval) :
    (γ.trans η) (firstHalf t) = γ t := by
  rw [Path.trans_apply]
  have h : ((firstHalf t : unitInterval) : ℝ) ≤ 1 / 2 := by
    dsimp [firstHalf]; have := t.property.2; linarith
  rw [dif_pos h]
  congr 1
  apply Subtype.ext
  dsimp [firstHalf]
  ring

private theorem trans_secondHalf {α : Type*} [PseudoEMetricSpace α] {x y z : α}
    (γ : Path x y) (η : Path y z) (t : unitInterval) :
    (γ.trans η) (secondHalf t) = η t := by
  by_cases ht : t = 0
  · subst t
    have : secondHalf 0 = half := by apply Subtype.ext; norm_num [secondHalf, half]
    rw [this, Path.trans_apply]
    simp [half]
  · rw [Path.trans_apply]
    have h : ¬ ((secondHalf t : unitInterval) : ℝ) ≤ 1 / 2 := by
      have hpos : (0 : ℝ) < t := by
        have : (0 : unitInterval) < t := lt_of_le_of_ne (zero_le : (0 : unitInterval) ≤ t) (Ne.symm ht)
        exact this
      dsimp [secondHalf]; linarith
    rw [dif_neg h]
    congr 1
    apply Subtype.ext
    dsimp [secondHalf]
    ring

theorem pathELength_trans {α : Type*} [PseudoEMetricSpace α]
    {x y z : α} (γ : Path x y) (η : Path y z) :
    pathELength (γ.trans η) = pathELength γ + pathELength η := by
  have h₁ : eVariationOn (fun t : unitInterval => (γ.trans η) t) (Set.Icc 0 half) =
      pathELength γ := by
    have h := eVariationOn.comp_eq_of_monotoneOn
      (fun t : unitInterval => (γ.trans η) t) firstHalf (firstHalf_mono.monotoneOn Set.univ)
    rw [firstHalf_image] at h
    simpa [pathELength, Function.comp_def, trans_firstHalf] using h.symm
  have h₂ : eVariationOn (fun t : unitInterval => (γ.trans η) t) (Set.Icc half 1) =
      pathELength η := by
    have h := eVariationOn.comp_eq_of_monotoneOn
      (fun t : unitInterval => (γ.trans η) t) secondHalf (secondHalf_mono.monotoneOn Set.univ)
    rw [secondHalf_image] at h
    simpa [pathELength, Function.comp_def, trans_secondHalf] using h.symm
  have h := eVariationOn.Icc_add_Icc (fun t : unitInterval => (γ.trans η) t)
    (s := Set.univ) (a := 0) (b := half) (c := 1)
    (zero_le : (0 : unitInterval) ≤ half) (unitInterval.le_one') (Set.mem_univ half)
  simp only [Set.univ_inter] at h
  rw [h₁, h₂, ← unitInterval.univ_eq_Icc] at h
  exact h.symm

theorem pathELength_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : pathELength (Path.segment x y) = edist x y := by
  apply le_antisymm _ (edist_le_pathELength _)
  have hval : eVariationOn (fun t : unitInterval => (t : ℝ)) Set.univ ≤ 1 := by
    have h := (show MonotoneOn (fun t : unitInterval => (t : ℝ)) Set.univ from
      fun _ _ _ _ hab => hab).eVariationOn_le (a := 0) (b := 1) (Set.mem_univ _) (Set.mem_univ _)
    simpa [unitInterval.univ_eq_Icc] using h
  have h := (lipschitzWith_lineMap x y : LipschitzWith (nndist x y)
    (AffineMap.lineMap x y : ℝ → E)).lipschitzOnWith.comp_eVariationOn_le
      (g := fun t : unitInterval => (t : ℝ)) (s := Set.univ) (Set.mapsTo_univ _ _)
  calc
    pathELength (Path.segment x y) ≤ (nndist x y : ℝ≥0∞) *
        eVariationOn (fun t : unitInterval => (t : ℝ)) Set.univ := by
      simpa [pathELength, Path.segment_apply, Function.comp_def] using h
    _ ≤ (nndist x y : ℝ≥0∞) * 1 := mul_le_mul_left' hval _
    _ = edist x y := by simp

end

end Q32Legacy

#print axioms Q32Legacy.pathELength
#print axioms Q32Legacy.edist_le_pathELength
#print axioms Q32Legacy.pathELength_refl
#print axioms Q32Legacy.pathELength_symm
#print axioms Q32Legacy.pathELength_trans
#print axioms Q32Legacy.pathELength_segment
