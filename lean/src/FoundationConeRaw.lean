import Q32Mathlib

/-!
# Raw angular cone quotient and candidate distance

No metric structure is installed: the triangle inequality and identification with
an intrinsic length metric are separate obligations.
-/

noncomputable section

open scoped NNReal

namespace Q32Legacy

/-- Equal radii, with the angular coordinate forgotten exactly at radius zero. -/
def coneRawSetoid (a : ℝ) : Setoid (ℝ≥0 × AddCircle a) where
  r p q := p.1 = q.1 ∧ (p.1 = 0 ∨ p.2 = q.2)
  iseqv := ⟨
    fun p => ⟨rfl, Or.inr rfl⟩,
    fun {p q} h => ⟨h.1.symm, h.2.elim (fun hp => Or.inl (h.1.symm.trans hp))
      (fun hp => Or.inr hp.symm)⟩,
    fun {p q t} h h' => ⟨h.1.trans h'.1,
      h.2.elim (fun hp => Or.inl hp) (fun hp =>
        h'.2.elim (fun hq => Or.inl (h.1.trans hq)) (fun hq => Or.inr (hp.trans hq)))⟩⟩

/-- The zero-radius circle collapsed to a single point. -/
def ConeRaw (a : ℝ) := Quotient (coneRawSetoid a)

def coneRawMk (a : ℝ) (r : ℝ≥0) (θ : AddCircle a) : ConeRaw a :=
  Quotient.mk (coneRawSetoid a) (r, θ)

def coneRawRadius {a : ℝ} : ConeRaw a → ℝ≥0 :=
  Quotient.lift Prod.fst (fun _ _ h => h.1)

def coneRawVertex (a : ℝ) : ConeRaw a := coneRawMk a 0 0

/-- The prescribed law-of-cosines expression on representatives. -/
def coneRawPairDist {a : ℝ} (p q : ℝ≥0 × AddCircle a) : ℝ :=
  Real.sqrt ((p.1 : ℝ)^2 + (q.1 : ℝ)^2 -
    2 * (p.1 : ℝ) * (q.1 : ℝ) * Real.cos (min Real.pi (dist p.2 q.2)))

theorem coneRawPairDist_congr_left {a : ℝ} (p p' q : ℝ≥0 × AddCircle a)
    (h : (coneRawSetoid a).r p p') : coneRawPairDist p q = coneRawPairDist p' q := by
  rcases p with ⟨r, θ⟩
  rcases p' with ⟨r', θ'⟩
  rcases q with ⟨s, φ⟩
  change r = r' ∧ (r = 0 ∨ θ = θ') at h
  rcases h with ⟨rfl, h | h⟩
  · simp [coneRawPairDist, h]
  · subst θ'
    rfl

theorem coneRawPairDist_congr_right {a : ℝ} (p q q' : ℝ≥0 × AddCircle a)
    (h : (coneRawSetoid a).r q q') : coneRawPairDist p q = coneRawPairDist p q' := by
  rcases p with ⟨r, θ⟩
  rcases q with ⟨s, φ⟩
  rcases q' with ⟨s', φ'⟩
  change s = s' ∧ (s = 0 ∨ φ = φ') at h
  rcases h with ⟨rfl, h | h⟩
  · simp [coneRawPairDist, h]
  · subst φ'
    rfl

/-- The candidate distance is a genuine two-variable quotient lift. -/
def coneRawDist {a : ℝ} : ConeRaw a → ConeRaw a → ℝ :=
  Quotient.lift₂ coneRawPairDist (fun p q p' q' hp hq =>
    (coneRawPairDist_congr_left p p' q hp).trans (coneRawPairDist_congr_right p' q q' hq))

theorem coneRawMk_eq_iff {a : ℝ} (r s : ℝ≥0) (θ φ : AddCircle a) :
    coneRawMk a r θ = coneRawMk a s φ ↔ r = s ∧ (r = 0 ∨ θ = φ) := by
  constructor
  · exact fun h => Quotient.exact h
  · exact fun h => Quotient.sound h

@[simp] theorem coneRawRadius_mk {a : ℝ} (r : ℝ≥0) (θ : AddCircle a) :
    coneRawRadius (coneRawMk a r θ) = r := rfl

theorem coneRawRadius_eq_zero_iff {a : ℝ} (x : ConeRaw a) :
    coneRawRadius x = 0 ↔ x = coneRawVertex a := by
  refine Quotient.inductionOn x ?_
  rintro ⟨r, θ⟩
  change r = 0 ↔ coneRawMk a r θ = coneRawMk a 0 0
  rw [coneRawMk_eq_iff]
  exact ⟨fun hr => ⟨hr, Or.inl hr⟩, fun h => h.1⟩

@[simp] theorem coneRawDist_mk {a : ℝ} (r s : ℝ≥0) (θ φ : AddCircle a) :
    coneRawDist (coneRawMk a r θ) (coneRawMk a s φ) =
      Real.sqrt ((r : ℝ)^2 + (s : ℝ)^2 -
        2 * (r : ℝ) * (s : ℝ) * Real.cos (min Real.pi (dist θ φ))) := rfl

/-- The radicand dominates the square of the difference of the radii. -/
theorem coneRawPair_radicand_lower {a : ℝ} (p q : ℝ≥0 × AddCircle a) :
    ((p.1 : ℝ) - (q.1 : ℝ))^2 ≤
      (p.1 : ℝ)^2 + (q.1 : ℝ)^2 -
        2 * (p.1 : ℝ) * (q.1 : ℝ) * Real.cos (min Real.pi (dist p.2 q.2)) := by
  have h : 0 ≤ (2 * (p.1 : ℝ) * (q.1 : ℝ)) *
      (1 - Real.cos (min Real.pi (dist p.2 q.2))) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
  nlinarith

theorem coneRawPair_radicand_nonneg {a : ℝ} (p q : ℝ≥0 × AddCircle a) :
    0 ≤ (p.1 : ℝ)^2 + (q.1 : ℝ)^2 -
      2 * (p.1 : ℝ) * (q.1 : ℝ) * Real.cos (min Real.pi (dist p.2 q.2)) :=
  (sq_nonneg _).trans (coneRawPair_radicand_lower p q)

theorem coneRawDist_nonneg {a : ℝ} (x y : ConeRaw a) : 0 ≤ coneRawDist x y := by
  induction x using Quotient.inductionOn with
  | _ p =>
    induction y using Quotient.inductionOn with
    | _ q => exact Real.sqrt_nonneg _

theorem coneRawDist_symm {a : ℝ} (x y : ConeRaw a) :
    coneRawDist x y = coneRawDist y x := by
  refine Quotient.inductionOn₂ x y ?_
  rintro ⟨r, θ⟩ ⟨s, φ⟩
  change coneRawDist (coneRawMk a r θ) (coneRawMk a s φ) =
    coneRawDist (coneRawMk a s φ) (coneRawMk a r θ)
  simp only [coneRawDist_mk, dist_comm θ φ]
  congr 1
  ring

theorem coneRawDist_radius_lower {a : ℝ} (x y : ConeRaw a) :
    |(coneRawRadius x : ℝ) - (coneRawRadius y : ℝ)| ≤ coneRawDist x y := by
  refine Quotient.inductionOn₂ x y ?_
  rintro ⟨r, θ⟩ ⟨s, φ⟩
  change |(r : ℝ) - (s : ℝ)| ≤ coneRawDist (coneRawMk a r θ) (coneRawMk a s φ)
  rw [coneRawDist_mk, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (coneRawPair_radicand_lower (r, θ) (s, φ))

theorem coneRawDist_vertex {a : ℝ} (x : ConeRaw a) :
    coneRawDist x (coneRawVertex a) = (coneRawRadius x : ℝ) := by
  refine Quotient.inductionOn x ?_
  rintro ⟨r, θ⟩
  change coneRawDist (coneRawMk a r θ) (coneRawMk a 0 0) = (r : ℝ)
  simp [coneRawDist_mk, Real.sqrt_sq (NNReal.coe_nonneg r)]

theorem coneRawVertex_dist {a : ℝ} (x : ConeRaw a) :
    coneRawDist (coneRawVertex a) x = (coneRawRadius x : ℝ) := by
  rw [coneRawDist_symm, coneRawDist_vertex]

/-- The proof in fact works for every real period: the library's circle is a
metric space for every parameter.  The positive-period binder records the
geometric domain specified for this interface. -/
theorem coneRawDist_eq_zero_iff {a : ℝ} (ha : 0 < a) (x y : ConeRaw a) :
    coneRawDist x y = 0 ↔ x = y := by
  refine Quotient.inductionOn₂ x y ?_
  rintro ⟨r, θ⟩ ⟨s, φ⟩
  change coneRawDist (coneRawMk a r θ) (coneRawMk a s φ) = 0 ↔
    coneRawMk a r θ = coneRawMk a s φ
  constructor
  · intro h
    have hrad := coneRawDist_radius_lower (coneRawMk a r θ) (coneRawMk a s φ)
    rw [h, coneRawRadius_mk, coneRawRadius_mk, abs_nonpos_iff, sub_eq_zero] at hrad
    have hrs : r = s := NNReal.coe_injective hrad
    subst s
    rw [coneRawMk_eq_iff]
    refine ⟨rfl, ?_⟩
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      have hrpos : 0 < (r : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg r)
        (Ne.symm (fun h => hr (NNReal.coe_eq_zero.mp h)))
      have hnonneg := coneRawPair_radicand_nonneg (r, θ) (r, φ)
      rw [coneRawDist_mk, Real.sqrt_eq_zero hnonneg] at h
      have hmul : (2 * (r : ℝ) * (r : ℝ)) *
          (1 - Real.cos (min Real.pi (dist θ φ))) = 0 := by nlinarith [h]
      have hfactor : 2 * (r : ℝ) * (r : ℝ) ≠ 0 := ne_of_gt (by positivity)
      have hcos : Real.cos (min Real.pi (dist θ φ)) = 1 := by
        have := (mul_eq_zero.mp hmul).resolve_left hfactor
        linarith
      have hdelta_nonneg : 0 ≤ min Real.pi (dist θ φ) := le_min Real.pi_pos.le dist_nonneg
      have hdelta_le : min Real.pi (dist θ φ) ≤ Real.pi := min_le_left _ _
      have hdelta_zero : min Real.pi (dist θ φ) = 0 :=
        (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])).mp hcos
      have hdist : dist θ φ = 0 := by
        by_contra hn
        have hdpos : 0 < dist θ φ := lt_of_le_of_ne dist_nonneg (Ne.symm hn)
        have : 0 < min Real.pi (dist θ φ) := lt_min Real.pi_pos hdpos
        linarith
      exact dist_eq_zero.mp hdist
  · intro h
    have h' := (coneRawMk_eq_iff r s θ φ).mp h
    rcases h' with ⟨rfl, hr | hθ⟩
    · subst r
      simp [coneRawDist_mk]
    · subst φ
      rw [coneRawDist_mk, dist_self, min_eq_right Real.pi_pos.le, Real.cos_zero]
      have : (r : ℝ)^2 + (r : ℝ)^2 - 2 * (r : ℝ) * (r : ℝ) * 1 = 0 := by ring
      rw [this, Real.sqrt_zero]

#print axioms coneRawSetoid
#print axioms ConeRaw
#print axioms coneRawMk
#print axioms coneRawRadius
#print axioms coneRawVertex
#print axioms coneRawPairDist
#print axioms coneRawPairDist_congr_left
#print axioms coneRawPairDist_congr_right
#print axioms coneRawDist
#print axioms coneRawMk_eq_iff
#print axioms coneRawRadius_mk
#print axioms coneRawRadius_eq_zero_iff
#print axioms coneRawDist_mk
#print axioms coneRawPair_radicand_lower
#print axioms coneRawPair_radicand_nonneg
#print axioms coneRawDist_nonneg
#print axioms coneRawDist_symm
#print axioms coneRawDist_eq_zero_iff
#print axioms coneRawDist_vertex
#print axioms coneRawVertex_dist
#print axioms coneRawDist_radius_lower

end Q32Legacy
