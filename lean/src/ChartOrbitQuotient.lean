import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

open Set

namespace Q32.FlatSurface.FourierParallel

/-- A uniform bound on the derivatives along one complete scalar orbit gives a
bound on all of its difference quotients, without any uniform chart lifetime. -/
theorem orbit_quotient_norm_le
    (u du : ℝ → ℂ) (M : ℝ)
    (hder : ∀ t, HasDerivAt u (du t) t) (hb : ∀ t, ‖du t‖ ≤ M)
    (t : ℝ) (ht : t ≠ 0) :
    ‖t⁻¹ • (u t - u 0)‖ ≤ M := by
  have h : ‖u t - u 0‖ ≤ M * ‖t‖ := by
    simpa using
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ => (hder x).hasDerivWithinAt) (fun x _ => hb x)
        (mem_univ (0 : ℝ)) (mem_univ t)
  rw [norm_smul, norm_inv]
  calc
    ‖t‖⁻¹ * ‖u t - u 0‖ ≤ ‖t‖⁻¹ * (M * ‖t‖) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (norm_nonneg _))
    _ = M := by rw [mul_comm M, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht), one_mul]

#print axioms orbit_quotient_norm_le

end Q32.FlatSurface.FourierParallel
