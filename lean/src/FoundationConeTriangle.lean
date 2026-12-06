import FoundationConeRaw
import Q32Mathlib

/-! The triangle inequality for the truncated angular cone formula.
No distance or topology instance is installed here. -/

noncomputable section

open scoped NNReal

namespace Q32Legacy

def coneCosineLength (r s : ℝ≥0) (t : ℝ) : ℝ :=
  Real.sqrt ((r : ℝ)^2 + (s : ℝ)^2 - 2 * (r : ℝ) * (s : ℝ) * Real.cos t)

theorem coneCosineLength_mono (r s : ℝ≥0) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ Real.pi) :
    coneCosineLength r s u ≤ coneCosineLength r s v := by
  apply Real.sqrt_le_sqrt
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hu hv huv
  have hp : 0 ≤ 2 * (r : ℝ) * (s : ℝ) := by positivity
  have hm := mul_nonneg hp (sub_nonneg.mpr hc)
  nlinarith

private def conePolarPoint (r : ℝ≥0) (θ : ℝ) : ℂ :=
  ⟨(r : ℝ) * Real.cos θ, (r : ℝ) * Real.sin θ⟩

private theorem conePolarPoint_norm_sub (r s : ℝ≥0) (u v : ℝ) :
    ‖conePolarPoint r u - conePolarPoint s v‖ = coneCosineLength r s (u - v) := by
  rw [← Real.sqrt_sq (norm_nonneg (conePolarPoint r u - conePolarPoint s v)),
    Complex.sq_norm]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, conePolarPoint,
    Real.cos_sub]
  linear_combination (r : ℝ)^2 * (Real.cos_sq_add_sin_sq u) +
    (s : ℝ)^2 * (Real.cos_sq_add_sin_sq v)

private theorem coneCosineLength_neg (r s : ℝ≥0) (u : ℝ) :
    coneCosineLength r s (-u) = coneCosineLength r s u := by
  simp [coneCosineLength]

/-- The untruncated law of cosines inequality follows from three planar points. -/
private theorem coneCosineLength_triangle_unclipped (r s t : ℝ≥0) (α β : ℝ) :
    coneCosineLength r t (α + β) ≤ coneCosineLength r s α + coneCosineLength s t β := by
  have h := dist_triangle (conePolarPoint r 0) (conePolarPoint s α)
    (conePolarPoint t (α + β))
  simp only [dist_eq_norm, conePolarPoint_norm_sub] at h
  simpa only [zero_sub, show α - (α + β) = -β by ring, coneCosineLength_neg] using h

/-- A clipped angular sum is bounded using the true planar triangle inequality. -/
theorem coneCosineLength_triangle (r s t : ℝ≥0) {α β : ℝ}
    (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi)
    (hβ0 : 0 ≤ β) (hβπ : β ≤ Real.pi) :
    coneCosineLength r t (min Real.pi (α + β)) ≤
      coneCosineLength r s α + coneCosineLength s t β := by
  by_cases hsum : α + β ≤ Real.pi
  · rw [min_eq_right hsum]
    exact coneCosineLength_triangle_unclipped r s t α β
  · have hsum' : Real.pi ≤ α + β := le_of_not_ge hsum
    have hβ'0 : 0 ≤ Real.pi - α := sub_nonneg.mpr hαπ
    have hβ'β : Real.pi - α ≤ β := by linarith
    have htri := coneCosineLength_triangle_unclipped r s t α (Real.pi - α)
    have hmono := coneCosineLength_mono s t hβ'0 hβ'β hβπ
    rw [min_eq_left hsum']
    have hangle : α + (Real.pi - α) = Real.pi := by ring
    rw [hangle] at htri
    linarith

/-- Truncating a metric at π retains its triangle inequality. -/
private theorem cone_clip_triangle {a : ℝ} (θ φ ψ : AddCircle a) :
    min Real.pi (dist θ ψ) ≤
      min Real.pi (min Real.pi (dist θ φ) + min Real.pi (dist φ ψ)) := by
  apply le_min (min_le_left _ _)
  by_cases h1 : Real.pi ≤ dist θ φ
  · rw [min_eq_left h1]
    have hpos : 0 ≤ min Real.pi (dist φ ψ) := le_min Real.pi_pos.le dist_nonneg
    linarith [min_le_left Real.pi (dist θ ψ)]
  · by_cases h2 : Real.pi ≤ dist φ ψ
    · rw [min_eq_left h2]
      have hpos : 0 ≤ min Real.pi (dist θ φ) := le_min Real.pi_pos.le dist_nonneg
      linarith [min_le_left Real.pi (dist θ ψ)]
    · rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)]
      exact (min_le_right _ _).trans (dist_triangle θ φ ψ)

/-- The prescribed raw cone distance satisfies the triangle inequality. -/
theorem coneRawDist_triangle {a : ℝ} (ha : 0 < a) (x y z : ConeRaw a) :
    coneRawDist x z ≤ coneRawDist x y + coneRawDist y z := by
  refine Quotient.inductionOn₃ x y z ?_
  rintro ⟨r, θ⟩ ⟨s, φ⟩ ⟨t, ψ⟩
  change coneRawDist (coneRawMk a r θ) (coneRawMk a t ψ) ≤
    coneRawDist (coneRawMk a r θ) (coneRawMk a s φ) +
      coneRawDist (coneRawMk a s φ) (coneRawMk a t ψ)
  simp only [coneRawDist_mk]
  change coneCosineLength r t (min Real.pi (dist θ ψ)) ≤
    coneCosineLength r s (min Real.pi (dist θ φ)) +
      coneCosineLength s t (min Real.pi (dist φ ψ))
  have hα0 : 0 ≤ min Real.pi (dist θ φ) := le_min Real.pi_pos.le dist_nonneg
  have hβ0 : 0 ≤ min Real.pi (dist φ ψ) := le_min Real.pi_pos.le dist_nonneg
  have hδ0 : 0 ≤ min Real.pi (dist θ ψ) := le_min Real.pi_pos.le dist_nonneg
  calc
    coneCosineLength r t (min Real.pi (dist θ ψ)) ≤
        coneCosineLength r t (min Real.pi (min Real.pi (dist θ φ) +
          min Real.pi (dist φ ψ))) :=
      coneCosineLength_mono r t hδ0 (cone_clip_triangle θ φ ψ) (min_le_left _ _)
    _ ≤ _ := coneCosineLength_triangle r s t hα0 (min_le_left _ _)
      hβ0 (min_le_left _ _)

#print axioms coneCosineLength
#print axioms coneCosineLength_mono
#print axioms conePolarPoint_norm_sub
#print axioms coneCosineLength_triangle_unclipped
#print axioms coneCosineLength_triangle
#print axioms cone_clip_triangle
#print axioms coneRawDist_triangle

end Q32Legacy
