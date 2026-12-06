import FourierParallelDefs

noncomputable section
open Set
namespace Q32.FlatSurface.FourierParallel

private theorem two_anchors (r : ℝ) (hr : 0 < r) (u : ℂ)
    (h₀ : ‖u‖ = r) (h₁ : ‖u - (r : ℂ)‖ = ‖(r : ℂ) * Complex.I - r‖) :
    u = (r : ℂ) * Complex.I ∨ u = -((r : ℂ) * Complex.I) := by
  have h0 : ‖u‖ ^ 2 = r ^ 2 := congrArg (fun t : ℝ => t ^ 2) h₀
  have h1 := congrArg (fun t : ℝ => t ^ 2) h₁
  change ‖u - (r : ℂ)‖ ^ 2 = ‖(r : ℂ) * Complex.I - r‖ ^ 2 at h1
  rw [Complex.sq_norm] at h0
  rw [Complex.sq_norm, Complex.sq_norm] at h1
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] at h0 h1
  have hre : u.re = 0 := (mul_right_inj' hr.ne').mp (by nlinarith)
  have him : u.im = r ∨ u.im = -r := by
    rw [hre] at h0
    exact eq_or_eq_neg_of_sq_eq_sq _ _ (by nlinarith)
  rcases him with h | h
  · left
    apply Complex.ext <;> simp [hre, h, Complex.mul_re, Complex.mul_im]
  · right
    apply Complex.ext <;> simp [hre, h, Complex.mul_re, Complex.mul_im]

private theorem unique_three (r : ℝ) (hr : 0 < r) (u v : ℂ)
    (h₀ : ‖u‖ = ‖v‖) (h₁ : ‖u - (r : ℂ)‖ = ‖v - (r : ℂ)‖)
    (h₂ : ‖u - (r : ℂ) * Complex.I‖ = ‖v - (r : ℂ) * Complex.I‖) : u = v := by
  have h0 := congrArg (fun t : ℝ => t ^ 2) h₀
  have h1 := congrArg (fun t : ℝ => t ^ 2) h₁
  have h2 := congrArg (fun t : ℝ => t ^ 2) h₂
  change ‖u‖ ^ 2 = ‖v‖ ^ 2 at h0
  change ‖u - (r : ℂ)‖ ^ 2 = ‖v - (r : ℂ)‖ ^ 2 at h1
  change ‖u - (r : ℂ) * Complex.I‖ ^ 2 = ‖v - (r : ℂ) * Complex.I‖ ^ 2 at h2
  rw [Complex.sq_norm, Complex.sq_norm] at h0 h1 h2
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] at h0 h1 h2
  apply Complex.ext <;> apply (mul_right_inj' hr.ne').mp <;> nlinarith

theorem metricDisk_open_signed_motion
    (S : Set Plane) (hS : IsOpen S) (T : Plane → Plane)
    (p : Plane) (hp : p ∈ S)
    (hT : ∀ x ∈ S, ∀ y ∈ S, dist (T x) (T y) = dist x y) :
    ∃ a : OrientedRigidMotion, ∃ s : Bool,
      ∀ x ∈ S, T x = a.apply (if s then star x else x) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS p hp
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hre : r < ε := half_lt_self hε
  have h₁ : p + (r : ℂ) ∈ S := hball (by
    simpa [Metric.mem_ball, dist_eq_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr] using hre)
  have h₂ : p + (r : ℂ) * Complex.I ∈ S := hball (by
    simpa [Metric.mem_ball, dist_eq_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr] using hre)
  let q : ℂ := (T (p+r) - T p) / (r : ℂ)
  have hq : ‖q‖ = 1 := by
    have h := hT _ h₁ _ hp
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at h
    simp [q, h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hr.ne']
  let Q : Circle := ⟨q, by
    change q ∈ Metric.sphere (0 : ℂ) 1
    rwa [Metric.mem_sphere, dist_zero_right]⟩
  let θ : Real.Angle := (Complex.arg q : ℝ)
  have hθ : (θ.toCircle : ℂ) = q := by
    change (Circle.exp (Complex.arg (Q : ℂ)) : ℂ) = (Q : ℂ)
    rw [Circle.exp_arg]
  let G (x : ℂ) := (T x - T p) / q
  have hg0 : G p = 0 := by simp [G]
  have hg1 : G (p+r) = (r : ℂ) := by
    have hd : T (p+r) - T p ≠ 0 := by
      intro he
      simp [q, he] at hq
    simp [G, q, div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hd]
  have hG (x : ℂ) (hx : x ∈ S) (y : ℂ) (hy : y ∈ S) :
      ‖G x - G y‖ = ‖x-y‖ := by
    have h := hT x hx y hy
    rw [dist_eq_norm, dist_eq_norm] at h
    rw [show G x - G y = (T x - T y) / q by
      dsimp [G]; rw [← sub_div]; congr 1; abel, norm_div, hq, div_one]
    exact h
  have hR : G (p + (r : ℂ) * Complex.I) = (r : ℂ) * Complex.I ∨
      G (p + (r : ℂ) * Complex.I) = -((r : ℂ) * Complex.I) := by
    apply two_anchors r hr
    · simpa [hg0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using
        hG _ h₂ _ hp
    · simpa [hg1, show p + (r : ℂ) * Complex.I - (p + (r : ℂ)) =
        (r : ℂ) * Complex.I - r by abel] using hG _ h₂ _ h₁
  have hqne : q ≠ 0 := by intro he; simp [he] at hq
  have recover (x v : ℂ) (h : G x = v) : T x = T p + q * v := by
    have hh := (div_eq_iff hqne).mp h
    rw [mul_comm, ← hh]
    abel
  rcases hR with h | h
  · refine ⟨⟨θ,T p - q*p⟩,false,fun x hx => ?_⟩
    have hsame : G x = x-p := by
      apply unique_three r hr
      · simpa [hg0] using hG _ hx _ hp
      · simpa [hg1, show x - (p + (r : ℂ)) = x - p - r by abel] using hG _ hx _ h₁
      · simpa [h, show x - (p + (r : ℂ) * Complex.I) =
          x - p - (r : ℂ) * Complex.I by abel] using hG _ hx _ h₂
    change T x = (θ.toCircle : ℂ) * x + (T p - q*p)
    rw [recover x (x-p) hsame, hθ, mul_sub]
    abel
  · refine ⟨⟨θ,T p - q*star p⟩,true,fun x hx => ?_⟩
    have hconj : star (G x) = x-p := by
      apply unique_three r hr
      · rw [norm_star]
        simpa [hg0] using hG _ hx _ hp
      · have hrstar : star (r : ℂ) = (r : ℂ) := by simp
        rw [← hrstar, ← star_sub, norm_star]
        simpa [hg1, show x - (p + (r : ℂ)) = x - p - r by abel] using hG _ hx _ h₁
      · have hh : star (-((r : ℂ) * Complex.I)) = (r : ℂ) * Complex.I := by simp [mul_comm]
        rw [← hh, ← star_sub, norm_star]
        simpa [h, show x - (p + (r : ℂ) * Complex.I) =
          x - p - (r : ℂ) * Complex.I by abel] using hG _ hx _ h₂
    have hsame : G x = star (x-p) := by
      simpa only [star_star] using congrArg star hconj
    change T x = (θ.toCircle : ℂ) * star x + (T p - q*star p)
    rw [recover x _ hsame, hθ, star_sub, mul_sub]
    abel

#print axioms metricDisk_open_signed_motion
end Q32.FlatSurface.FourierParallel
