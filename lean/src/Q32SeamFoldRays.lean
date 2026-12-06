import Q32SeamReflectionAlgebra
import Q32ActualFoldContact

noncomputable section
open Classical Set
namespace Q32.Geometry
open Billiard

theorem q32_rigid_velocity_ray (g : Q32Legacy.OrientedRigidMotion) (θ : Direction) (u : ℝ) :
    g.apply (u • velocity θ) = ray (g.apply 0,g.angle+θ) u := by
  unfold ray Q32Legacy.OrientedRigidMotion.apply
  simp only [q32_velocity_add,Prod.fst,Prod.snd,mul_zero,zero_add]
  change velocity g.angle * (u • velocity θ) + g.translation =
    g.translation + u • (velocity g.angle * velocity θ)
  simp [Complex.real_smul]
  ring

theorem q32_rigid_reflected_velocity_ray (g : Q32Legacy.OrientedRigidMotion) (θ : Direction) (u : ℝ) :
    g.apply (star (u • velocity θ)) = ray (g.apply 0,g.angle + (-θ)) u := by
  rw [star_smul]
  have h : star u = u := rfl
  rw [h,← q32_velocity_neg]
  exact q32_rigid_velocity_ray g (-θ) u

theorem q32_seam_fold_two_rays (g : Q32Legacy.OrientedRigidMotion) (b : Bool)
    (θ : Direction) (h : (velocity θ).im ≠ 0)
    (ϕ : Inclination) (hϕ : directionInclination g.angle = ϕ) :
    ∃ α β : Direction, NonTangent ϕ α ∧ β = reflect ϕ α ∧
      (∀ u < (0:ℝ), g.apply (Q32Legacy.q32_seamHalfFold b (u • velocity θ)) = ray (g.apply 0,α) u) ∧
      (∀ u > (0:ℝ), g.apply (Q32Legacy.q32_seamHalfFold b (u • velocity θ)) = ray (g.apply 0,β) u) := by
  let w := velocity θ
  have hθ : directionInclination θ ≠ 0 := fun he => h ((q32_velocity_im_eq_zero θ).mpr he)
  have hPlus : NonTangent ϕ (g.angle+θ) := by
    unfold NonTangent
    rw [q32_directionInclination_add,hϕ]
    intro he
    exact hθ (add_left_cancel (he.trans (add_zero ϕ).symm))
  have hMinus : NonTangent ϕ (g.angle+(-θ)) := by
    unfold NonTangent
    rw [q32_directionInclination_add,q32_directionInclination_neg,hϕ]
    intro he
    exact hθ (neg_eq_zero.mp (add_left_cancel (he.trans (add_zero ϕ).symm)))
  have hRefl := q32_seam_reflect_direction ϕ g.angle θ hϕ
  by_cases hs : if b then 0 ≤ w.im else w.im ≤ 0
  · refine ⟨g.angle+(-θ),g.angle+θ,hMinus,hRefl.2.symm,?_,?_⟩
    · intro u hu
      have hn : ¬ (if b then 0 ≤ (u • w).im else (u • w).im ≤ 0) := by
        change w.im ≠ 0 at h
        simp only [Complex.smul_im,smul_eq_mul]
        cases b
        · exact not_le_of_gt (mul_pos_of_neg_of_neg hu (lt_of_le_of_ne hs h))
        · exact not_le_of_gt (mul_neg_of_neg_of_pos hu (lt_of_le_of_ne hs h.symm))
      rw [Q32Legacy.q32_seamHalfFold,if_neg hn]
      exact q32_rigid_reflected_velocity_ray g θ u
    · intro u hu
      have hp : if b then 0 ≤ (u • w).im else (u • w).im ≤ 0 := by
        simp only [Complex.smul_im,smul_eq_mul]
        cases b
        · exact mul_nonpos_of_nonneg_of_nonpos hu.le hs
        · exact mul_nonneg hu.le hs
      rw [Q32Legacy.q32_seamHalfFold,if_pos hp]
      exact q32_rigid_velocity_ray g θ u
  · refine ⟨g.angle+θ,g.angle+(-θ),hPlus,hRefl.1.symm,?_,?_⟩
    · intro u hu
      have hp : if b then 0 ≤ (u • w).im else (u • w).im ≤ 0 := by
        simp only [Complex.smul_im,smul_eq_mul]
        cases b
        · exact mul_nonpos_of_nonpos_of_nonneg hu.le (lt_of_not_ge hs).le
        · exact mul_nonneg_of_nonpos_of_nonpos hu.le (lt_of_not_ge hs).le
      rw [Q32Legacy.q32_seamHalfFold,if_pos hp]
      exact q32_rigid_velocity_ray g θ u
    · intro u hu
      have hn : ¬ (if b then 0 ≤ (u • w).im else (u • w).im ≤ 0) := by
        simp only [Complex.smul_im,smul_eq_mul]
        cases b
        · exact not_le_of_gt (mul_pos hu (lt_of_not_ge hs))
        · exact not_le_of_gt (mul_neg_of_pos_of_neg hu (lt_of_not_ge hs))
      rw [Q32Legacy.q32_seamHalfFold,if_neg hn]
      exact q32_rigid_reflected_velocity_ray g θ u

#print axioms q32_seam_fold_two_rays
end Q32.Geometry
