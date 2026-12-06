import FoundationConeTriangle

/-!
# Metric and properness of the angular cone

The metric is the raw truncated-cosine distance, with its triangle inequality
proved in `FoundationConeTriangle`.  This file does not identify that distance
with an intrinsic path-length metric or construct a local flat atlas.
-/

noncomputable section
open scoped NNReal
namespace Q32Legacy

/-- The closed radial parameter disk is compact for any positive circle period. -/
theorem coneRaw_compact_parameterDisk (a : ℝ) [Fact (0 < a)] (R : ℝ≥0) :
    IsCompact (Set.Icc 0 R ×ˢ (Set.univ : Set (AddCircle a))) := by
  exact isCompact_Icc.prod isCompact_univ

/-- The candidate distance on representatives is jointly continuous. -/
theorem coneRawPairDist_continuous {a : ℝ} :
    Continuous (fun pq : (ℝ≥0 × AddCircle a) × (ℝ≥0 × AddCircle a) =>
      coneRawPairDist pq.1 pq.2) := by
  unfold coneRawPairDist
  fun_prop

/-- The radial sublevel set is exactly the image of the closed parameter disk. -/
theorem coneRaw_image_parameterDisk {a : ℝ} (R : ℝ≥0) :
    (fun p : ℝ≥0 × AddCircle a => coneRawMk a p.1 p.2) ''
        (Set.Icc 0 R ×ˢ (Set.univ : Set (AddCircle a))) =
      {x : ConeRaw a | coneRawRadius x ≤ R} := by
  ext x
  constructor
  · rintro ⟨⟨r, θ⟩, hr, rfl⟩
    exact hr.1.2
  · intro hx
    refine Quotient.inductionOn x ?_ hx
    rintro ⟨r, θ⟩ hr
    exact ⟨(r, θ), ⟨⟨bot_le, hr⟩, trivial⟩, rfl⟩

/-- On the diagonal, the representative formula vanishes. -/
theorem coneRawPairDist_self {a : ℝ} [Fact (0 < a)]
    (p : ℝ≥0 × AddCircle a) : coneRawPairDist p p = 0 := by
  change coneRawDist (coneRawMk a p.1 p.2) (coneRawMk a p.1 p.2) = 0
  exact (coneRawDist_eq_zero_iff Fact.out _ _).2 rfl

/-- The representative formula tends to zero on approach to its second argument. -/
theorem coneRawPairDist_tendsto_self {a : ℝ} [Fact (0 < a)]
    (p : ℝ≥0 × AddCircle a) :
    Filter.Tendsto (fun q => coneRawPairDist q p) (nhds p) (nhds 0) := by
  have h : Continuous (fun q => coneRawPairDist q p) :=
    coneRawPairDist_continuous.comp (continuous_id.prodMk continuous_const)
  simpa only [coneRawPairDist_self] using h.tendsto p

/-- A candidate-distance bound controls the radius without using the triangle law. -/
theorem coneRawRadius_le_of_coneRawDist_le {a : ℝ} (x y : ConeRaw a) (R : ℝ)
    (h : coneRawDist x y ≤ R) :
    (coneRawRadius x : ℝ) ≤ (coneRawRadius y : ℝ) + R := by
  have hlower := coneRawDist_radius_lower x y
  have hle := le_abs_self ((coneRawRadius x : ℝ) - (coneRawRadius y : ℝ))
  linarith

/-- The sole cone metric: its triangle field is the proved raw triangle theorem. -/
instance coneRawMetricSpace (a : ℝ) [Fact (0 < a)] : MetricSpace (ConeRaw a) where
  dist := coneRawDist
  dist_self x := (coneRawDist_eq_zero_iff Fact.out x x).2 rfl
  dist_comm := coneRawDist_symm
  dist_triangle := coneRawDist_triangle Fact.out
  eq_of_dist_eq_zero := fun h => (coneRawDist_eq_zero_iff Fact.out _ _).1 h

theorem coneRaw_dist_eq {a : ℝ} [Fact (0 < a)] (x y : ConeRaw a) :
    dist x y = coneRawDist x y := rfl

theorem coneRawRadius_lipschitz {a : ℝ} [Fact (0 < a)] :
    LipschitzWith 1 (@coneRawRadius a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one, one_mul, NNReal.dist_eq, coneRaw_dist_eq] using
    coneRawDist_radius_lower x y

theorem coneRawRadius_continuous {a : ℝ} [Fact (0 < a)] :
    Continuous (@coneRawRadius a) :=
  coneRawRadius_lipschitz.continuous

/-- Continuity is with respect to the just-constructed cone metric. -/
theorem coneRawMk_continuous {a : ℝ} [Fact (0 < a)] :
    Continuous (fun p : ℝ≥0 × AddCircle a => coneRawMk a p.1 p.2) := by
  rw [continuous_iff_continuous_dist]
  change Continuous (fun pq : (ℝ≥0 × AddCircle a) × (ℝ≥0 × AddCircle a) =>
    coneRawPairDist pq.1 pq.2)
  exact coneRawPairDist_continuous

/-- Every finite radial sublevel is the continuous image of a compact disk. -/
theorem coneRaw_isCompact_radius_le {a : ℝ} [Fact (0 < a)] (R : ℝ≥0) :
    IsCompact {x : ConeRaw a | coneRawRadius x ≤ R} := by
  rw [← coneRaw_image_parameterDisk R]
  exact (coneRaw_compact_parameterDisk a R).image coneRawMk_continuous

/-- Closed balls at the vertex are compact, including negative radii. -/
theorem coneRaw_isCompact_closedBall_vertex {a : ℝ} [Fact (0 < a)] (R : ℝ) :
    IsCompact (Metric.closedBall (coneRawVertex a) R) := by
  by_cases hR : 0 ≤ R
  · have hset : Metric.closedBall (coneRawVertex a) R =
        {x : ConeRaw a | coneRawRadius x ≤ R.toNNReal} := by
      ext x
      simp only [Metric.mem_closedBall, coneRaw_dist_eq, coneRawDist_vertex,
        Set.mem_setOf_eq, ← NNReal.coe_le_coe, Real.coe_toNNReal R hR]
    rw [hset]
    exact coneRaw_isCompact_radius_le R.toNNReal
  · rw [Metric.closedBall_eq_empty.mpr (lt_of_not_ge hR)]
    exact isCompact_empty

/-- Any closed ball is a closed subset of a compact vertex-centered ball. -/
instance coneRawProperSpace (a : ℝ) [Fact (0 < a)] : ProperSpace (ConeRaw a) where
  isCompact_closedBall y R := by
    refine (coneRaw_isCompact_closedBall_vertex (R + (coneRawRadius y : ℝ))).of_isClosed_subset
      Metric.isClosed_closedBall ?_
    intro x hx
    rw [Metric.mem_closedBall] at hx ⊢
    calc
      dist x (coneRawVertex a) ≤ dist x y + dist y (coneRawVertex a) := dist_triangle _ _ _
      _ ≤ R + dist y (coneRawVertex a) := add_le_add hx le_rfl
      _ = R + (coneRawRadius y : ℝ) := by rw [coneRaw_dist_eq, coneRawDist_vertex]

theorem coneRaw_completeSpace (a : ℝ) [Fact (0 < a)] : CompleteSpace (ConeRaw a) :=
  inferInstance

#print axioms coneRaw_compact_parameterDisk
#print axioms coneRawPairDist_continuous
#print axioms coneRaw_image_parameterDisk
#print axioms coneRawPairDist_self
#print axioms coneRawPairDist_tendsto_self
#print axioms coneRawRadius_le_of_coneRawDist_le
#print axioms coneRawMetricSpace
#print axioms coneRaw_dist_eq
#print axioms coneRawRadius_lipschitz
#print axioms coneRawRadius_continuous
#print axioms coneRawMk_continuous
#print axioms coneRaw_isCompact_radius_le
#print axioms coneRaw_isCompact_closedBall_vertex
#print axioms coneRawProperSpace
#print axioms coneRaw_completeSpace

end Q32Legacy
