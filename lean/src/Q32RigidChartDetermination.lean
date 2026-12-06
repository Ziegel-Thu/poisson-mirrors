import FlatSurfaceDefs

noncomputable section
open Set
namespace Q32.FlatSurface

/-- Three nearby independent anchors determine both real coordinates.
Used to extend the orientation from an interior sheet to a seam chart. -/
theorem q32_plane_eq_of_dist_on_open (W : Set Plane) (hW : IsOpen W) (hne : W.Nonempty)
    (x y : Plane) (h : ∀ w ∈ W, dist x w = dist y w) : x = y := by
  obtain ⟨w,hw⟩ := hne
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hW w hw
  let a := r/2
  have ha : 0 < a := by positivity
  let u := w + (a : ℂ)
  let v := w + (a : ℂ)*Complex.I
  have hu : u ∈ W := by
    apply hsub
    change dist (w + (a : ℂ)) w < r
    rw [dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg ha.le]
    dsimp [a]; linarith
  have hv : v ∈ W := by
    apply hsub
    change dist (w + (a : ℂ)*Complex.I) w < r
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Complex.norm_I,
      mul_one,Real.norm_of_nonneg ha.le]
    dsimp [a]; linarith
  have hsq (z : ℂ) (hz : z ∈ W) :
      (x.re-z.re)^2+(x.im-z.im)^2 = (y.re-z.re)^2+(y.im-z.im)^2 := by
    have hh := congrArg (fun t : ℝ => t^2) (h z hz)
    simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hh
    simpa only [pow_two] using hh
  have h0 := hsq w hw
  have h1 := hsq u hu
  have h2 := hsq v hv
  simp only [u,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero] at h1
  simp only [v,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,zero_sub,neg_zero,
    mul_one,add_zero] at h2
  have hre : a * (x.re - y.re) = 0 := by nlinarith only [h1,h0]
  have him : a * (x.im - y.im) = 0 := by nlinarith only [h2,h0]
  exact Complex.ext (sub_eq_zero.mp ((mul_eq_zero.mp hre).resolve_left ha.ne'))
    (sub_eq_zero.mp ((mul_eq_zero.mp him).resolve_left ha.ne'))

theorem q32_isometry_agrees_rigid_on_patch {V W : Set Plane} {f : Plane → Plane}
    (hf : Isometry (fun x : V => f x.val)) (hWV : W ⊆ V) (hW : IsOpen W)
    (hne : W.Nonempty) (g : OrientedRigidMotion)
    (hg : EqOn f g.apply W) : EqOn f g.apply V := by
  intro x hx
  have he : f x = g.apply x := q32_plane_eq_of_dist_on_open (g.apply '' W)
    (g.toIsometryEquiv.toHomeomorph.isOpenMap _ hW) (hne.image _ ) _ _ (by
      rintro _ ⟨w,hw,rfl⟩
      calc
        dist (f x) (g.apply w) = dist (f x) (f w) := by rw [hg hw]
        _ = dist x w := hf.dist_eq ⟨x,hx⟩ ⟨w,hWV hw⟩
        _ = dist (g.apply x) (g.apply w) := (g.isometry.dist_eq x w).symm)
  exact he

#print axioms q32_isometry_agrees_rigid_on_patch
end Q32.FlatSurface
