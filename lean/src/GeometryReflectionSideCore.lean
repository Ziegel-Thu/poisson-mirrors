import GeometryTraceGerm

noncomputable section
open Set
open scoped NNReal Topology Classical

namespace Q32.Geometry.ReflectionSide

/-- Signed coordinate normal to the line at angle θ. -/
def normal (θ : ℝ) (v : Plane) : ℝ :=
  Real.cos θ * v.im - Real.sin θ * v.re

theorem normal_sub (θ : ℝ) (v w : Plane) :
    normal θ (v - w) = normal θ v - normal θ w := by
  simp [normal]
  ring

theorem normal_add (θ : ℝ) (v w : Plane) :
    normal θ (v + w) = normal θ v + normal θ w := by
  simp [normal]
  ring

theorem normal_smul (θ r : ℝ) (v : Plane) :
    normal θ (r • v) = r * normal θ v := by
  simp [normal]
  ring

theorem normal_unitDirection (θ : ℝ) : normal θ (unitDirection θ) = 0 := by
  simp only [normal, unitDirection, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem velocity_real (a : ℝ) : Billiard.velocity (a : Direction) = unitDirection a := by
  simp only [Billiard.velocity, Real.Angle.coe_toCircle, Real.Angle.cos_coe,
    Real.Angle.sin_coe, unitDirection]

theorem normal_velocity_real (θ a : ℝ) :
    normal θ (Billiard.velocity (a : Direction)) = Real.sin (a - θ) := by
  rw [velocity_real]
  simp only [normal, unitDirection, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Real.sin_sub]
  ring

theorem normal_reflect (θ : ℝ) (α : Direction) :
    normal θ (Billiard.velocity (Billiard.reflect (θ : Inclination) α)) =
      -normal θ (Billiard.velocity α) := by
  induction α using Real.Angle.induction_on with
  | _ a =>
    rw [Billiard.reflect, Billiard.doubleInclination_coe, ← Real.Angle.coe_sub,
      normal_velocity_real, normal_velocity_real]
    rw [show 2 * θ - a - θ = -(a - θ) by ring, Real.sin_neg]

theorem normal_velocity_ne_zero (θ : ℝ) (α : Direction)
    (hn : Billiard.NonTangent (θ : Inclination) α) :
    normal θ (Billiard.velocity α) ≠ 0 := by
  induction α using Real.Angle.induction_on with
  | _ a =>
    rw [normal_velocity_real]
    intro hz
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hz
    apply hn
    rw [Billiard.directionInclination_coe]
    apply sub_eq_zero.mp
    rw [← AddCircle.coe_sub]
    exact (AddCircle.coe_eq_zero_iff Real.pi).mpr
      ⟨k, by simpa only [zsmul_eq_mul] using hk⟩

theorem carrier_normal (s : Segment) (θ : ℝ)
    (hθ : (θ : Inclination) = s.inclination) (y : Plane) (hy : y ∈ s.carrier) :
    normal θ y = normal θ s.center := by
  rw [s.carrier_of_angle θ hθ] at hy
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  simp only [normal_add, normal_smul, endpointMinusAt, endpointPlusAt,
    normal_sub, normal_unitDirection, mul_zero, sub_zero, add_zero]
  rw [← add_mul, hab, one_mul]

theorem exists_ball_avoids_other_mirrors (E : MirrorEnvironment) (p : Plane) (i : E.Index)
    (hother : ∀ j : E.Index, j ≠ i → p ∉ (E.mirror j).carrier) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball p r, ∀ j : E.Index, j ≠ i →
      y ∉ (E.mirror j).carrier := by
  let F := E.restrict {j : E.Index | j ≠ i}
  have hclosed : IsClosed F.mirrors := TraceLocality.mirrors_closed F
  have hpnot : p ∈ F.mirrorsᶜ := by
    intro hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
    exact hother j.val j.property hj
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl p hpnot
  refine ⟨r, hr, ?_⟩
  intro y hy j hji hj
  exact (hball hy) (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)

theorem reflected_segment_normal_ne_zero (θ : ℝ) (p : Plane) (α : Direction)
    (t : ℝ) (ht : 0 < t) (hn : Billiard.NonTangent (θ : Inclination) α)
    (y : Plane)
    (hy : y ∈ segment ℝ (p - t • Billiard.velocity α)
      (p + t • Billiard.velocity (Billiard.reflect (θ : Inclination) α))) :
    normal θ (y - p) ≠ 0 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  have heq : normal θ
      (a • (p - t • Billiard.velocity α) +
        b • (p + t • Billiard.velocity (Billiard.reflect (θ : Inclination) α)) - p) =
      -t * normal θ (Billiard.velocity α) := by
    simp only [normal_sub, normal_add, normal_smul, normal_reflect]
    calc
      _ = (a + b) * (normal θ p - t * normal θ (Billiard.velocity α)) -
          normal θ p := by ring
      _ = _ := by rw [hab]; ring
  rw [heq]
  exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt ht)) (normal_velocity_ne_zero θ α hn)

/-- Equal short incoming and reflected displacements can be joined inside
the vacant set. Local finiteness excludes every other mirror; both endpoint
vectors have the same nonzero signed normal component for the selected mirror. -/
theorem ordinary_reflection_connector
    (E : MirrorEnvironment) (p : Plane) (α : Direction) (i : E.Index)
    (hord : Billiard.OrdinaryContact E p α i) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t < r →
      segment ℝ (p - t • Billiard.velocity α)
        (p + t • Billiard.velocity (Billiard.reflect (E.mirror i).inclination α))
          ⊆ E.vacant := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (E.mirror i).inclination
  obtain ⟨r, hr, hother⟩ := exists_ball_avoids_other_mirrors E p i hord.2.1
  refine ⟨r, hr, ?_⟩
  intro t ht htr y hy
  have hdleft : dist (p - t • Billiard.velocity α) p = t := by
    rw [dist_eq_norm]
    have heq : p - t • Billiard.velocity α - p = -(t • Billiard.velocity α) := by abel
    rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      Billiard.norm_velocity, mul_one]
  have hdright : dist
      (p + t • Billiard.velocity (Billiard.reflect (E.mirror i).inclination α)) p = t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, Billiard.norm_velocity, mul_one]
  have hball : y ∈ Metric.ball p r :=
    (convex_ball p r).segment_subset
      (by simpa only [Metric.mem_ball, hdleft] using htr)
      (by simpa only [Metric.mem_ball, hdright] using htr) hy
  intro hmirrors
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmirrors
  by_cases hji : j = i
  · subst j
    have hny := carrier_normal (E.mirror i) θ hθ y hj
    have hnp := carrier_normal (E.mirror i) θ hθ p
      (TraceLocality.ordinaryContact_carrier E p α i hord)
    have hz : normal θ (y - p) = 0 := by rw [normal_sub, hny, hnp, sub_self]
    exact reflected_segment_normal_ne_zero θ p α t ht
      (by simpa only [hθ] using hord.2.2) y (by simpa only [hθ] using hy) hz
  · exact hother y hball j hji hj

#print axioms Q32.Geometry.ReflectionSide.carrier_normal
#print axioms Q32.Geometry.ReflectionSide.exists_ball_avoids_other_mirrors
#print axioms Q32.Geometry.ReflectionSide.reflected_segment_normal_ne_zero
#print axioms Q32.Geometry.ReflectionSide.ordinary_reflection_connector

end Q32.Geometry.ReflectionSide
