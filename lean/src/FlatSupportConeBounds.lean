import FlatSurfaceDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Elementary bounds for the prescribed raw cone distance.  These statements
only use the quotient circle and the law of cosines; no area or cone-chart
compatibility is assumed. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace Q32.FlatSurface

/-- Bounded radial coordinates make the raw cone distance Lipschitz in the
ordinary polar coordinates, including radius zero. -/
theorem coneMassRawDist_polar_le (a : ℝ) (r s : ℝ≥0) (θ φ R : ℝ)
    (hR : 0 ≤ R) (hr : (r : ℝ) ≤ R) (hs : (s : ℝ) ≤ R) :
    coneRawDist (coneRawMk a r (θ : AddCircle a)) (coneRawMk a s (φ : AddCircle a)) ≤
      |(r : ℝ) - (s : ℝ)| + R * |θ - φ| := by
  have hangle : dist (θ : AddCircle a) (φ : AddCircle a) ≤ |θ - φ| := by
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    simpa only [Real.norm_eq_abs] using
      (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples a) (m := θ - φ))
  let d := min Real.pi (dist (θ : AddCircle a) (φ : AddCircle a))
  have hd0 : 0 ≤ d := le_min Real.pi_pos.le dist_nonneg
  have hd : d ≤ |θ - φ| := (min_le_right _ _).trans hangle
  have hd2 : d ^ 2 ≤ |θ - φ| ^ 2 :=
    (sq_le_sq₀ hd0 (abs_nonneg _)).2 hd
  have hrs : (r : ℝ) * (s : ℝ) ≤ R ^ 2 := by
    simpa only [pow_two] using mul_le_mul hr hs s.property hR
  have hprod : (r : ℝ) * (s : ℝ) * d ^ 2 ≤ R ^ 2 * |θ - φ| ^ 2 :=
    (mul_le_mul_of_nonneg_right hrs (sq_nonneg d)).trans
      (mul_le_mul_of_nonneg_left hd2 (sq_nonneg R))
  have hcos := Real.one_sub_sq_div_two_le_cos (x := d)
  have hcos' := mul_le_mul_of_nonneg_left hcos
    (show 0 ≤ 2 * (r : ℝ) * (s : ℝ) by positivity)
  have hrad : (r : ℝ) ^ 2 + (s : ℝ) ^ 2 -
      2 * (r : ℝ) * (s : ℝ) * Real.cos d ≤
      ((r : ℝ) - (s : ℝ)) ^ 2 + (r : ℝ) * (s : ℝ) * d ^ 2 := by
    nlinarith [hcos']
  change Real.sqrt ((r : ℝ) ^ 2 + (s : ℝ) ^ 2 -
    2 * (r : ℝ) * (s : ℝ) * Real.cos d) ≤ _
  refine Real.sqrt_le_iff.mpr
    ⟨add_nonneg (abs_nonneg _) (mul_nonneg hR (abs_nonneg _)), ?_⟩
  calc
    (r : ℝ) ^ 2 + (s : ℝ) ^ 2 - 2 * (r : ℝ) * (s : ℝ) * Real.cos d ≤
        ((r : ℝ) - (s : ℝ)) ^ 2 + (r : ℝ) * (s : ℝ) * d ^ 2 := hrad
    _ ≤ ((r : ℝ) - (s : ℝ)) ^ 2 + R ^ 2 * |θ - φ| ^ 2 :=
      add_le_add le_rfl hprod
    _ ≤ (|(r : ℝ) - (s : ℝ)| + R * |θ - φ|) ^ 2 := by
      have hcross := mul_nonneg (abs_nonneg ((r : ℝ) - (s : ℝ)))
        (mul_nonneg hR (abs_nonneg (θ - φ)))
      nlinarith [sq_abs ((r : ℝ) - (s : ℝ))]

#print axioms coneMassRawDist_polar_le
end Q32.FlatSurface
