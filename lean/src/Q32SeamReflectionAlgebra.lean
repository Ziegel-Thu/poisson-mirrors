import Q32ActualAffineGerms
import Q32ContactDichotomy

noncomputable section
open Set
namespace Q32.Geometry
open Billiard FlatSurface

local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

theorem q32_directionInclination_add (θ φ : Direction) :
    directionInclination (θ+φ) = directionInclination θ + directionInclination φ := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective φ
  change directionInclination ((x : Direction)+(y : Direction)) =
    directionInclination (x : Direction) + directionInclination (y : Direction)
  rw [← Real.Angle.coe_add x y, directionInclination_coe, directionInclination_coe,
    directionInclination_coe,AddCircle.coe_add]

theorem q32_directionInclination_neg (θ : Direction) :
    directionInclination (-θ) = -directionInclination θ := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  change directionInclination (-(x : Direction)) = -directionInclination (x : Direction)
  calc
    directionInclination (-(x : Direction)) = directionInclination ((-x : ℝ) : Direction) :=
      congrArg directionInclination (Real.Angle.coe_neg x).symm
    _ = -directionInclination (x : Direction) := by simp only [directionInclination_coe,AddCircle.coe_neg]

theorem q32_double_directionInclination (θ : Direction) :
    doubleInclination (directionInclination θ) = θ+θ := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  change doubleInclination (directionInclination (x : Direction)) = ((x : Direction)+(x : Direction))
  rw [directionInclination_coe,doubleInclination_coe,← Real.Angle.coe_add,two_mul]

theorem q32_velocity_add (θ φ : Direction) :
    velocity (θ+φ) = velocity θ * velocity φ := by
  simp [velocity,Real.Angle.toCircle_add]

theorem q32_velocity_neg (θ : Direction) : velocity (-θ) = star (velocity θ) := by
  change ((-θ).toCircle : ℂ) = star (θ.toCircle : ℂ)
  rw [Real.Angle.toCircle_neg,Circle.coe_inv_eq_conj]
  rfl

theorem q32_velocity_im_eq_zero (θ : Direction) :
    (velocity θ).im = 0 ↔ directionInclination θ = 0 := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  change (velocity (x : Direction)).im = 0 ↔ directionInclination (x : Direction) = 0
  rw [directionInclination_coe,AddCircle.coe_eq_zero_iff]
  simpa [velocity,Real.Angle.toCircle_coe,Circle.coe_exp,Complex.exp_mul_I,zsmul_eq_mul,← Complex.ofReal_sin]
    using (Real.sin_eq_zero_iff (x := x))

theorem q32_seam_reflect_direction (φ : Inclination) (g θ : Direction)
    (hg : directionInclination g = φ) :
    reflect φ (g+θ) = g + (-θ) ∧ reflect φ (g+(-θ)) = g+θ := by
  rw [← hg]
  constructor <;> rw [reflect,q32_double_directionInclination] <;> abel

theorem q32_frameInclination (s : Segment) (g : Q32Legacy.OrientedRigidMotion)
    (hl : g.apply '' {z : ℂ | z.im = 0} = (q32_legacySegment s).supportingLine) :
    directionInclination g.angle = s.inclination := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective s.inclination
  have hx' : (x : Q32Legacy.Inclination) = (q32_legacySegment s).inclination := hx
  have hmem (a : ℝ) : g.apply (a : ℂ) ∈ (q32_legacySegment s).supportingLine := by
    rw [← hl]
    exact ⟨_,by simp,rfl⟩
  have he (a : ℝ) : ∃ t : ℝ, g.apply (a : ℂ) = s.center + t • Q32Legacy.unitDirection x := by
    have hh := hmem a
    rw [(q32_legacySegment s).supportingLine_of_angle x hx'] at hh
    exact hh
  obtain ⟨a,ha⟩ := he 0
  obtain ⟨b,hb⟩ := he 1
  have hd : velocity g.angle = (b-a) • velocity (x : Direction) := by
    have hd := congrArg₂ (· - ·) hb ha
    simp only [Complex.ofReal_one,Complex.ofReal_zero,Q32Legacy.OrientedRigidMotion.apply,
      mul_one,mul_zero,zero_add,add_sub_cancel_right] at hd
    have hu : Q32Legacy.unitDirection x = velocity (x : Direction) := by
      simp [Q32Legacy.unitDirection,velocity,Complex.exp_mul_I]
    simp only [hu] at hd
    change velocity g.angle = _ at hd
    rw [hd,sub_smul]
    abel
  have hh : velocity (g.angle + -(x : Direction)) = ((b-a : ℝ) : ℂ) := by
    rw [q32_velocity_add,q32_velocity_neg,hd,Complex.real_smul,mul_assoc]
    have ht : velocity (x : Direction) * star (velocity (x : Direction)) = 1 := by
      rw [Complex.star_def,Complex.mul_conj]
      rw [← Complex.sq_norm,norm_velocity]
      norm_num
    rw [ht,mul_one]
  have h0 := (q32_velocity_im_eq_zero (g.angle + -(x : Direction))).mp (by rw [hh]; simp)
  rw [q32_directionInclination_add,q32_directionInclination_neg,directionInclination_coe,hx] at h0
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h0)

#print axioms q32_seam_reflect_direction
#print axioms q32_frameInclination
end Q32.Geometry
