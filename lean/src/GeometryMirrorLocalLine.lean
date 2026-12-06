import Q32LegacySegmentGeometry

/-!
# Local supporting line of an actual mirror

The line is the affine span of the complete closed carrier.  At an interior
point, strict parameter margins give a ball on which the carrier fills this
line.  A finite environment contributes only closed, point-avoiding other
carriers, so the same normal form holds for the full mirror union locally.
-/

noncomputable section
open Set

namespace Q32Legacy

private def parameterMap (c u : Plane) : ℝ →ᵃ[ℝ] Plane :=
  AffineMap.const ℝ ℝ c + (LinearMap.toSpanSingleton ℝ Plane u).toAffineMap

private theorem parameterMap_apply (c u : Plane) (r : ℝ) :
    parameterMap c u r = c + r • u := by
  simp [parameterMap]

private theorem carrierAt_parameter (c : Plane) (l θ : ℝ) (hl : 0 < l) :
    carrierAt c l θ = (fun r : ℝ => c + r • unitDirection θ) '' Icc (-l / 2) (l / 2) := by
  let f := parameterMap c (unitDirection θ)
  have hf (r : ℝ) : f r = c + r • unitDirection θ := parameterMap_apply _ _ _
  change carrierAt c l θ = f '' Icc (-l / 2) (l / 2)
  rw [← segment_eq_Icc (by linarith : -l / 2 ≤ l / 2), image_segment]
  simp [carrierAt, endpointMinusAt, endpointPlusAt, hf, neg_div, sub_eq_add_neg]

private theorem interiorAt_parameter (c : Plane) (l θ : ℝ) (hl : 0 < l) :
    interiorAt c l θ = (fun r : ℝ => c + r • unitDirection θ) '' Ioo (-l / 2) (l / 2) := by
  let f := parameterMap c (unitDirection θ)
  have hf (r : ℝ) : f r = c + r • unitDirection θ := parameterMap_apply _ _ _
  change interiorAt c l θ = f '' Ioo (-l / 2) (l / 2)
  rw [← openSegment_eq_Ioo (by linarith : -l / 2 < l / 2), image_openSegment]
  simp [interiorAt, endpointMinusAt, endpointPlusAt, hf, neg_div, sub_eq_add_neg]

private theorem lineMap_endpoints (c : Plane) (l θ r : ℝ) :
    AffineMap.lineMap (endpointMinusAt c l θ) (endpointPlusAt c l θ) r =
      c + (-l / 2 + r * l) • unitDirection θ := by
  simp only [AffineMap.lineMap_apply, endpointMinusAt, endpointPlusAt, vsub_eq_sub,
    vadd_eq_add, add_smul, mul_smul]
  module

namespace Segment

/-- The actual affine span of the entire closed mirror carrier. -/
def supportingLine (s : Segment) : Set Plane :=
  (affineSpan ℝ s.carrier : Set Plane)

/-- Any real representative of the inclination parametrizes the same affine span. -/
theorem supportingLine_of_angle (s : Segment) (θ : ℝ)
    (hθ : (θ : Inclination) = s.inclination) :
    s.supportingLine = {z : Plane | ∃ t : ℝ, z = s.center + t • unitDirection θ} := by
  have hspan : affineSpan ℝ s.carrier =
      affineSpan ℝ {endpointMinusAt s.center s.length θ, endpointPlusAt s.center s.length θ} := by
    rw [s.carrier_of_angle θ hθ, carrierAt, ← convexHull_pair, affineSpan_convexHull]
  ext z
  change z ∈ affineSpan ℝ s.carrier ↔ ∃ t : ℝ, z = s.center + t • unitDirection θ
  rw [hspan, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨-s.length / 2 + r * s.length, by simpa [lineMap_endpoints] using hr.symm⟩
  · rintro ⟨t, ht⟩
    refine ⟨(t + s.length / 2) / s.length, ?_⟩
    have hl : s.length ≠ 0 := ne_of_gt s.length_pos
    have hcalc : -s.length / 2 + (t + s.length / 2) / s.length * s.length = t := by
      field_simp
      <;> ring
    rw [lineMap_endpoints, hcalc, ht]

/-- A genuine interior point has positive margins to the two endpoints. -/
theorem exists_ball_carrier_eq_supportingLine (s : Segment) (p : Plane)
    (hp : p ∈ s.relativeInterior) :
    ∃ r : ℝ, 0 < r ∧
      s.carrier ∩ Metric.ball p r = s.supportingLine ∩ Metric.ball p r := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective s.inclination
  rw [s.relativeInterior_of_angle θ hθ, interiorAt_parameter _ _ _ s.length_pos] at hp
  obtain ⟨a, ha, hpa⟩ := hp
  let r : ℝ := min (a - (-s.length / 2)) (s.length / 2 - a)
  have hr : 0 < r := lt_min (sub_pos.mpr ha.1) (sub_pos.mpr ha.2)
  refine ⟨r, hr, ?_⟩
  apply Set.Subset.antisymm
  · intro z ⟨hz, hb⟩
    exact ⟨subset_affineSpan ℝ s.carrier hz, hb⟩
  · intro z ⟨hz, hb⟩
    have hz' : ∃ t : ℝ, z = s.center + t • unitDirection θ := by
      simpa only [s.supportingLine_of_angle θ hθ, Set.mem_setOf_eq] using hz
    obtain ⟨t, rfl⟩ := hz'
    have hdist : dist (s.center + t • unitDirection θ) p = |t - a| := by
      rw [← hpa, dist_eq_norm]
      have heq : s.center + t • unitDirection θ - (s.center + a • unitDirection θ) =
          (t - a) • unitDirection θ := by rw [sub_smul]; abel
      rw [heq, norm_smul, Real.norm_eq_abs, norm_unitDirection, mul_one]
    have hta : |t - a| < r := by
      have := Metric.mem_ball.mp hb
      rwa [hdist] at this
    have hbounds := abs_lt.mp hta
    have hl := min_le_left (a - (-s.length / 2)) (s.length / 2 - a)
    have hu := min_le_right (a - (-s.length / 2)) (s.length / 2 - a)
    have ht : t ∈ Icc (-s.length / 2) (s.length / 2) := ⟨by dsimp [r] at hbounds; linarith,
      by dsimp [r] at hbounds; linarith⟩
    refine ⟨?_, hb⟩
    rw [s.carrier_of_angle θ hθ, carrierAt_parameter _ _ _ s.length_pos]
    exact ⟨t, ht, rfl⟩

end Segment

namespace MirrorEnvironment

/-- Away from all other carriers, the complete finite mirror union has the
same small-ball normal form as the supporting line of the selected mirror. -/
theorem exists_ball_mirrors_eq_supportingLine
    (E : MirrorEnvironment) [Finite E.Index] (i : E.Index) (p : Plane)
    (hp : p ∈ (E.mirror i).relativeInterior)
    (hother : ∀ j : E.Index, j ≠ i → p ∉ (E.mirror j).carrier) :
    ∃ r : ℝ, 0 < r ∧
      E.mirrors ∩ Metric.ball p r = (E.mirror i).supportingLine ∩ Metric.ball p r := by
  let other : Set Plane := ⋃ j : {j : E.Index // j ≠ i}, (E.mirror j.1).carrier
  have hclosed : IsClosed other := isClosed_iUnion_of_finite fun j => (E.mirror j.1).isClosed_carrier
  have hpnot : p ∈ otherᶜ := by
    intro hp'
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp'
    exact hother j.1 j.2 hj
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl p hpnot
  obtain ⟨r₂, hr₂, hball₂⟩ := (E.mirror i).exists_ball_carrier_eq_supportingLine p hp
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  have hb₁ : Metric.ball p (min r₁ r₂) ⊆ Metric.ball p r₁ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hb₂ : Metric.ball p (min r₁ r₂) ⊆ Metric.ball p r₂ :=
    Metric.ball_subset_ball (min_le_right _ _)
  apply Set.Subset.antisymm
  · intro z ⟨hz, hb⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
    have hji : j = i := by
      by_contra hji
      have hzo : z ∈ other := Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩
      exact (hball₁ (hb₁ hb)) hzo
    subst j
    exact ⟨(Set.mem_of_mem_inter_left (hball₂ ▸ (show z ∈ (E.mirror i).carrier ∩ Metric.ball p r₂ from ⟨hj, hb₂ hb⟩))), hb⟩
  · intro z ⟨hz, hb⟩
    have hzc : z ∈ (E.mirror i).carrier := by
      have : z ∈ (E.mirror i).supportingLine ∩ Metric.ball p r₂ := ⟨hz, hb₂ hb⟩
      rw [← hball₂] at this
      exact this.1
    exact ⟨Set.mem_iUnion.mpr ⟨i, hzc⟩, hb⟩

end MirrorEnvironment

#print axioms Q32Legacy.Segment.supportingLine
#print axioms Q32Legacy.Segment.supportingLine_of_angle
#print axioms Q32Legacy.Segment.exists_ball_carrier_eq_supportingLine
#print axioms Q32Legacy.MirrorEnvironment.exists_ball_mirrors_eq_supportingLine

end Q32Legacy
