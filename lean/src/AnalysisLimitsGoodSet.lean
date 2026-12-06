import Q32Mathlib

namespace Q32

/-- Points whose entire orbit segment from `0` to `T` stays strictly above `c`. -/
def goodOrbitSet {α : Type*} (Φ : ℝ → α → α) (r : α → ℝ)
    (T c : ℝ) : Set α :=
  {z | ∀ t ∈ Set.Icc (0 : ℝ) T, c < r (Φ t z)}

/-- Compactness upgrades strict safety on the segment to a uniform positive margin.
The empty segment is handled separately. -/
theorem goodOrbitSet_uniform_margin
    {α : Type*} (Φ : ℝ → α → α) (r : α → ℝ) (T c : ℝ)
    (hcont : ∀ z, Continuous (fun t : ℝ => r (Φ t z))) (z : α) :
    z ∈ goodOrbitSet Φ r T c ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, c + ε ≤ r (Φ t z) := by
  constructor
  · intro hz
    by_cases hT : 0 ≤ T
    · obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
        ⟨0, ⟨le_rfl, hT⟩⟩ (hcont z).continuousOn
      refine ⟨r (Φ t₀ z) - c, sub_pos.mpr (hz t₀ ht₀), ?_⟩
      intro t ht
      have hmin' := hmin ht
      change r (Φ t₀ z) ≤ r (Φ t z) at hmin'
      linarith
    · refine ⟨1, zero_lt_one, ?_⟩
      intro t ht
      exact False.elim (hT (le_trans ht.1 ht.2))
  · rintro ⟨ε, hε, hmargin⟩ t ht
    exact lt_of_lt_of_le (lt_add_of_pos_right c hε) (hmargin t ht)

/-- Joint measurability is not assumed: separate space measurability and orbit
continuity suffice. The countable test uses a *non-strict* bound with an
explicit positive uniform margin, not strict inequalities at dense times. -/
theorem measurableSet_goodOrbitSet
    {α : Type*} [MeasurableSpace α] (Φ : ℝ → α → α) (r : α → ℝ)
    (T c : ℝ) (hspace : ∀ t, Measurable (fun z => r (Φ t z)))
    (hcont : ∀ z, Continuous (fun t : ℝ => r (Φ t z))) :
    MeasurableSet (goodOrbitSet Φ r T c) := by
  classical
  let K := Set.Icc (0 : ℝ) T
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense K
  letI : Countable D := hDcount.to_subtype
  have hset : goodOrbitSet Φ r T c =
      ⋃ n : ℕ, ⋂ d : D, {z | c + 1 / ((n : ℝ) + 1) ≤ r (Φ ((d : K) : ℝ) z)} := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro hz
      obtain ⟨ε, hε, hmargin⟩ :=
        (goodOrbitSet_uniform_margin Φ r T c hcont z).mp hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine ⟨n, fun d => ?_⟩
      have hd := hmargin ((d : K) : ℝ) (d : K).property
      linarith
    · rintro ⟨n, hn⟩
      apply (goodOrbitSet_uniform_margin Φ r T c hcont z).mpr
      refine ⟨1 / ((n : ℝ) + 1), one_div_pos.mpr (by positivity), ?_⟩
      intro t ht
      have hclosed : IsClosed {u : K | c + 1 / ((n : ℝ) + 1) ≤ r (Φ (u : ℝ) z)} :=
        isClosed_le continuous_const ((hcont z).comp continuous_subtype_val)
      have htest (u : K) : c + 1 / ((n : ℝ) + 1) ≤ r (Φ (u : ℝ) z) :=
        hDdense.induction
          (P := fun u : K => c + 1 / ((n : ℝ) + 1) ≤ r (Φ (u : ℝ) z))
          (fun u hu => hn ⟨u, hu⟩) hclosed u
      exact htest ⟨t, ht⟩
  rw [hset]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun d =>
    measurableSet_le measurable_const (hspace ((d : K) : ℝ))

/-- Forward transport to the strictly safe region at each admissible time. -/
theorem goodOrbitSet_image_subset
    {α : Type*} (Φ : ℝ → α → α) (r : α → ℝ) (T c t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Φ t '' goodOrbitSet Φ r T c ⊆ {z | c < r z} := by
  rintro z ⟨x, hx, rfl⟩
  exact hx t ht

/-- The negative-time pullback is safe, using the actual group inverse law. -/
theorem goodOrbitSet_preimage_neg_subset
    {α : Type*} (Φ : ℝ → α → α) (r : α → ℝ)
    (hzero : ∀ z, Φ 0 z = z)
    (hadd : ∀ s t : ℝ, ∀ z, Φ (s + t) z = Φ s (Φ t z))
    (T c t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (Φ (-t)) ⁻¹' goodOrbitSet Φ r T c ⊆ {z | c < r z} := by
  intro z hz
  have hinv : Φ t (Φ (-t) z) = z := by
    rw [← hadd t (-t) z, add_neg_cancel, hzero]
  have hs := hz t ht
  change c < r z
  simpa only [hinv] using hs

/-- The extended-valued, independent branch permits a constant infinite radius. -/
def goodOrbitSetTop {α : Type*} (Φ : ℝ → α → α) (r : α → WithTop ℝ)
    (T c : ℝ) : Set α :=
  {z | ∀ t ∈ Set.Icc (0 : ℝ) T, (c : WithTop ℝ) < r (Φ t z)}

theorem goodOrbitSetTop_const_top
    {α : Type*} (Φ : ℝ → α → α) (T c : ℝ) :
    goodOrbitSetTop Φ (fun _ => ⊤) T c = Set.univ := by
  ext z
  simp only [goodOrbitSetTop, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  intro t ht
  exact WithTop.coe_lt_top c

-- Boundary checks: an empty time interval, and the singleton time interval.
example {α : Type*} (Φ : ℝ → α → α) (r : α → ℝ) (T c : ℝ) (hT : T < 0) :
    goodOrbitSet Φ r T c = Set.univ := by
  ext z
  simp only [goodOrbitSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  intro t ht
  exact False.elim (not_le_of_gt hT (le_trans ht.1 ht.2))

example {α : Type*} (Φ : ℝ → α → α) (r : α → ℝ) (c : ℝ) :
    goodOrbitSet Φ r 0 c = {z | c < r (Φ 0 z)} := by
  ext z
  simp [goodOrbitSet]

#print axioms goodOrbitSet
#print axioms goodOrbitSet_uniform_margin
#print axioms measurableSet_goodOrbitSet
#print axioms goodOrbitSet_image_subset
#print axioms goodOrbitSet_preimage_neg_subset
#print axioms goodOrbitSetTop
#print axioms goodOrbitSetTop_const_top

end Q32
