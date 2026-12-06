import GeometryIntrinsicLocal

/-! The intrinsic metric on a separate copy of an open connected planar domain. -/

open Set
open scoped ENNReal

namespace Q32Legacy

/-- A separate type whose metric will be the intrinsic path metric on `U`. -/
structure IntrinsicDomain (U : Set ℂ) where
  point : U

private theorem intrinsicEDist_ne_top (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (x y : U) :
    intrinsicEDist U x y ≠ ⊤ :=
  (intrinsicEDist_lt_top Fact.out Fact.out x y).ne

/-- The metric induced by the infimum of lengths of paths in the domain. -/
noncomputable instance intrinsicDomainMetricSpace (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] : MetricSpace (IntrinsicDomain U) where
  dist x y := (intrinsicEDist U x.point y.point).toReal
  dist_self x := by simp only [intrinsicEDist_self, ENNReal.toReal_zero]
  dist_comm x y := by rw [intrinsicEDist_comm]
  dist_triangle x y z := by
    have hxy := intrinsicEDist_ne_top U x.point y.point
    have hyz := intrinsicEDist_ne_top U y.point z.point
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxy, hyz⟩)
      (intrinsicEDist_triangle U x.point y.point z.point)
    simpa only [ENNReal.toReal_add hxy hyz] using h
  eq_of_dist_eq_zero {x y} h := by
    have hzero : intrinsicEDist U x.point y.point = 0 := by
      have h' := congrArg ENNReal.ofReal h
      simpa only [ENNReal.ofReal_toReal (intrinsicEDist_ne_top U x.point y.point),
        ENNReal.ofReal_zero] using h'
    have hp : x.point = y.point := (intrinsicEDist_eq_zero_iff U _ _).mp hzero
    cases x with
    | mk x =>
      cases y with
      | mk y =>
        cases hp
        rfl

theorem intrinsicDomain_dist_eq (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (x y : IntrinsicDomain U) :
    dist x y = (intrinsicEDist U x.point y.point).toReal := rfl

theorem intrinsicDomain_edist_eq (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (x y : IntrinsicDomain U) :
    edist x y = intrinsicEDist U x.point y.point := by
  rw [edist_dist, intrinsicDomain_dist_eq, ENNReal.ofReal_toReal
    (intrinsicEDist_ne_top U x.point y.point)]

private theorem continuous_intrinsicDomain_point (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] :
    Continuous (fun x : IntrinsicDomain U => x.point) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_edist_le
  intro x y
  simpa only [one_mul, intrinsicDomain_edist_eq, Subtype.edist_eq] using
    (edist_le_intrinsicEDist U x.point y.point)

/-- The inverse map is continuous because the two distances agree in a small ball. -/
private theorem continuous_intrinsicDomain_mk (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] :
    Continuous (IntrinsicDomain.mk : U → IntrinsicDomain U) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨r, hr, hball, heq⟩ := intrinsicEDist_locally_eq_edist (Fact.out : IsOpen U) x
  refine ⟨min r ε, lt_min hr hε, ?_⟩
  intro y hy
  have hyball : (y : ℂ) ∈ Metric.ball (x : ℂ) r := by
    rw [Metric.mem_ball]
    exact lt_of_lt_of_le (by simpa only [Subtype.dist_eq] using hy) (min_le_left r ε)
  have hxball : (x : ℂ) ∈ Metric.ball (x : ℂ) r := Metric.mem_ball_self hr
  have hd : dist (IntrinsicDomain.mk y) (IntrinsicDomain.mk x) = dist y x := by
    rw [dist_edist, intrinsicDomain_edist_eq]
    change (intrinsicEDist U y x).toReal = dist y x
    rw [heq y x hyball hxball, ← Subtype.edist_eq, ← dist_edist]
  rw [hd]
  exact lt_of_lt_of_le hy (min_le_right r ε)

/-- The intrinsic and ambient topologies are related by the actual point map. -/
noncomputable def intrinsicDomainHomeomorph (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] : IntrinsicDomain U ≃ₜ U where
  toFun := IntrinsicDomain.point
  invFun := IntrinsicDomain.mk
  left_inv x := by cases x; rfl
  right_inv x := rfl
  continuous_toFun := continuous_intrinsicDomain_point U
  continuous_invFun := continuous_intrinsicDomain_mk U

theorem intrinsicDomainHomeomorph_apply (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (x : IntrinsicDomain U) :
    intrinsicDomainHomeomorph U x = x.point := rfl

theorem intrinsicDomainHomeomorph_symm_apply (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (x : U) :
    (intrinsicDomainHomeomorph U).symm x = IntrinsicDomain.mk x := rfl

/-- On a small ambient ball, the point map preserves the actual distances. -/
theorem intrinsicDomain_point_locally_isometry (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (x : IntrinsicDomain U) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (x.point : ℂ) r ⊆ U ∧
      Isometry (fun y : {y : IntrinsicDomain U //
        (y.point : ℂ) ∈ Metric.ball (x.point : ℂ) r} => (y.1.point : ℂ)) := by
  obtain ⟨r, hr, hball, heq⟩ :=
    intrinsicEDist_locally_eq_edist (Fact.out : IsOpen U) x.point
  refine ⟨r, hr, hball, ?_⟩
  intro y z
  change edist (y.1.point : ℂ) (z.1.point : ℂ) = edist y z
  rw [Subtype.edist_eq, intrinsicDomain_edist_eq]
  exact (heq y.1.point z.1.point y.2 z.2).symm

end Q32Legacy

#print axioms Q32Legacy.IntrinsicDomain
#print axioms Q32Legacy.IntrinsicDomain.mk
#print axioms Q32Legacy.IntrinsicDomain.point
#print axioms Q32Legacy.intrinsicDomainMetricSpace
#print axioms Q32Legacy.intrinsicDomain_dist_eq
#print axioms Q32Legacy.intrinsicDomain_edist_eq
#print axioms Q32Legacy.intrinsicDomainHomeomorph
#print axioms Q32Legacy.intrinsicDomainHomeomorph_apply
#print axioms Q32Legacy.intrinsicDomainHomeomorph_symm_apply
#print axioms Q32Legacy.intrinsicDomain_point_locally_isometry
