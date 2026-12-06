import Q32DoubledHalfDistance

noncomputable section
open Set
open scoped NNReal ENNReal unitInterval
namespace Q32Legacy

theorem q32_polar_norm (r : ℝ≥0) (θ : ℝ) : ‖coneSectorPolar r θ‖ = (r : ℝ) := by
  rw [coneSectorPolar_eq_exp,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  simp

theorem q32_closedSector_radius {a l u : ℝ} (z : coneClosedPlaneSector l u) :
    (coneRawRadius (coneClosedPlaneSectorToCone (a := a) l u z) : ℝ) = ‖z.val‖ := by
  obtain ⟨r,θ,hθ,hz,hm⟩ := coneClosedPlaneSectorToCone_witness (a := a) z
  rw [hm,hz,coneRawRadius_mk,q32_polar_norm]

theorem q32_radial_path_in_radius {a : ℝ} [Fact (0 < a)] (r s : ℝ≥0) (θ : AddCircle a)
    (t : unitInterval) :
    (coneRawRadius (coneRawRadialPath r s θ t) : ℝ) ≤ max (r : ℝ) (s : ℝ) := by
  let R := max (r : ℝ) (s : ℝ)
  have hseg : Path.segment (r : ℝ) (s : ℝ) t ∈ segment ℝ (r : ℝ) (s : ℝ) := by
    rw [← Path.range_segment]
    exact ⟨t,rfl⟩
  have hR0 : 0 ≤ R := (NNReal.coe_nonneg r).trans (le_max_left _ _)
  have h : Path.segment (r : ℝ) (s : ℝ) t ∈ Icc 0 R :=
    convex_Icc (𝕜 := ℝ) 0 R |>.segment_subset
      ⟨NNReal.coe_nonneg r,le_max_left _ _⟩ ⟨NNReal.coe_nonneg s,le_max_right _ _⟩ hseg
  change ((coneRawRadius (coneRawMk a _ _)) : ℝ) ≤ R
  rw [coneRawRadius_mk,Real.coe_toNNReal _ h.1]
  exact h.2

theorem q32_via_vertex_path_in_radius {a : ℝ} [Fact (0 < a)] (r s : ℝ≥0)
    (θ φ : AddCircle a) (t : unitInterval) :
    (coneRawRadius (coneRawViaVertexPath r s θ φ t) : ℝ) ≤ max (r : ℝ) (s : ℝ) := by
  unfold coneRawViaVertexPath
  rw [Path.trans_apply]
  split
  · exact (q32_radial_path_in_radius r 0 θ _).trans
      (max_le (le_max_left _ _) (by exact_mod_cast NNReal.coe_nonneg r |>.trans (le_max_left _ _)))
  · change (coneRawRadius (coneRawRadialPath 0 s φ _) : ℝ) ≤ _
    exact (q32_radial_path_in_radius 0 s φ _).trans
      (max_le (by exact_mod_cast NNReal.coe_nonneg s |>.trans (le_max_right _ _)) (le_max_right _ _))

theorem q32_sector_chord_in_radius {a l u : ℝ} [Fact (0 < a)]
    (hlt : l < u) (ha : u-l ≤ a/2) (hπ : u-l < Real.pi)
    (z w : coneClosedPlaneSector l u) (t : unitInterval) :
    (coneRawRadius (coneClosedSectorChordPath hlt ha hπ z w t) : ℝ) ≤
      max ‖z.val‖ ‖w.val‖ := by
  let R := max ‖z.val‖ ‖w.val‖
  change (coneRawRadius (coneClosedPlaneSectorToCone (a := a) l u
    ⟨Path.segment z.val w.val t,coneClosedPlaneSector_segment_mem hlt hπ z w t⟩) : ℝ) ≤ R
  rw [q32_closedSector_radius]
  have hz : z.val ∈ Metric.closedBall (0 : ℂ) R := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using le_max_left ‖z.val‖ ‖w.val‖
  have hw : w.val ∈ Metric.closedBall (0 : ℂ) R := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using le_max_right ‖z.val‖ ‖w.val‖
  have hseg : Path.segment z.val w.val t ∈ segment ℝ z.val w.val := by
    rw [← Path.range_segment]
    exact ⟨t,rfl⟩
  have hh := (convex_closedBall (0 : ℂ) R).segment_subset hz hw hseg
  simpa only [Metric.mem_closedBall,dist_zero_right] using hh

theorem q32_cone_chord_in_radius {a : ℝ} [Fact (0 < a)] (r s : ℝ≥0) {θ φ : ℝ}
    (hlt : θ < φ) (ha : φ-θ ≤ a/2) (hπ : φ-θ < Real.pi) (t : unitInterval) :
    (coneRawRadius (coneRawChordPath r s hlt ha hπ t) : ℝ) ≤ max (r : ℝ) (s : ℝ) := by
  let z : coneClosedPlaneSector θ φ :=
    ⟨coneSectorPolar r θ,⟨r,θ,⟨le_rfl,hlt.le⟩,rfl⟩⟩
  let w : coneClosedPlaneSector θ φ :=
    ⟨coneSectorPolar s φ,⟨s,φ,⟨hlt.le,le_rfl⟩,rfl⟩⟩
  change (coneRawRadius (coneClosedSectorChordPath hlt ha hπ z w t) : ℝ) ≤ _
  have h := q32_sector_chord_in_radius hlt ha hπ z w t
  change _ ≤ max ‖coneSectorPolar r θ‖ ‖coneSectorPolar s φ‖ at h
  simpa only [q32_polar_norm] using h

theorem q32_exists_shortChord_in_radius {a : ℝ} [Fact (0 < a)]
    (r s : ℝ≥0) (θ φ : ℝ) (ha : |θ-φ| ≤ a/2) (hπ : |θ-φ| < Real.pi) :
    ∃ γ : Path (coneRawMk a r (θ : AddCircle a)) (coneRawMk a s (φ : AddCircle a)),
      pathELength γ = edist (coneRawMk a r (θ : AddCircle a)) (coneRawMk a s (φ : AddCircle a)) ∧
      ∀ t, (coneRawRadius (γ t) : ℝ) ≤ max (r : ℝ) (s : ℝ) := by
  rcases lt_trichotomy θ φ with hlt | heq | hgt
  · have ha' : φ-θ ≤ a/2 := by rw [abs_le] at ha; linarith [ha.1]
    have hπ' : φ-θ < Real.pi := by rw [abs_lt] at hπ; linarith [hπ.1]
    exact ⟨coneRawChordPath r s hlt ha' hπ',coneRawChordPath_length r s hlt ha' hπ',
      q32_cone_chord_in_radius r s hlt ha' hπ'⟩
  · subst φ
    exact ⟨coneRawRadialPath r s (θ : AddCircle a),coneRawRadialPath_length r s _,
      q32_radial_path_in_radius r s _⟩
  · have ha' : θ-φ ≤ a/2 := by rw [abs_le] at ha; linarith [ha.2]
    have hπ' : θ-φ < Real.pi := by rw [abs_lt] at hπ; linarith [hπ.2]
    refine ⟨(coneRawChordPath s r hgt ha' hπ').symm,?_,fun t => ?_⟩
    · rw [pathELength_symm,coneRawChordPath_length,edist_comm]
    · rw [Path.symm_apply]
      exact (q32_cone_chord_in_radius s r hgt ha' hπ' (unitInterval.symm t)).trans_eq (max_comm _ _)

theorem q32_cone_minimal_path_in_radius {a : ℝ} [Fact (0 < a)] (x y : ConeRaw a) :
    ∃ γ : Path x y, pathELength γ = edist x y ∧
      ∀ t, (coneRawRadius (γ t) : ℝ) ≤ max (coneRawRadius x : ℝ) (coneRawRadius y : ℝ) := by
  obtain ⟨⟨r,α⟩,rfl⟩ := Quotient.exists_rep x
  obtain ⟨⟨s,β⟩,rfl⟩ := Quotient.exists_rep y
  change ∃ γ : Path (coneRawMk a r α) (coneRawMk a s β),
    pathELength γ = edist (coneRawMk a r α) (coneRawMk a s β) ∧
    ∀ t, (coneRawRadius (γ t) : ℝ) ≤ max (r : ℝ) (s : ℝ)
  by_cases hlarge : Real.pi ≤ dist α β
  · exact ⟨coneRawViaVertexPath r s α β,coneRawViaVertexPath_minimizing r s α β hlarge,
      q32_via_vertex_path_in_radius r s α β⟩
  · have hshort : dist β α < Real.pi := by rw [dist_comm]; exact lt_of_not_ge hlarge
    obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective α
    obtain ⟨d,hd,hdist,hbound⟩ := coneRaw_exists_shortest_angle α β
    have hφ : ((θ+d : ℝ) : AddCircle a) = β := by
      rw [AddCircle.coe_add,hθ,hd]
      abel
    have hdiff : |θ-(θ+d)| = |d| := by rw [show θ-(θ+d) = -d by ring,abs_neg]
    have ha : |θ-(θ+d)| ≤ a/2 := by rw [hdiff]; exact hbound
    have hπ : |θ-(θ+d)| < Real.pi := by rw [hdiff,hdist]; exact hshort
    obtain ⟨γ,hγ,hb⟩ := q32_exists_shortChord_in_radius r s θ (θ+d) ha hπ
    refine ⟨γ.cast (congrArg (coneRawMk a r) hθ.symm)
      (congrArg (coneRawMk a s) hφ.symm),?_,hb⟩
    change pathELength γ = _
    rw [← hθ,← hφ]
    exact hγ

/-- The minimizing hinge for opposite closed halves can always be chosen
at radius at most the larger endpoint radius. -/
theorem q32_cone_hinge_in_radius (β : ℝ) (hβ : 0 < β) :
    letI : Fact (0 < 2*β) := ⟨mul_pos two_pos hβ⟩
    ∀ (x y : ConeRaw (2*β)), x ∈ coneWedgeSet β →
      y ∈ q32_coneReflection '' coneWedgeSet β →
      ∃ z ∈ coneWedgeSet β ∩ q32_coneReflection '' coneWedgeSet β,
        dist x z + dist y z = dist x y ∧
        (coneRawRadius z : ℝ) ≤ max (coneRawRadius x : ℝ) (coneRawRadius y : ℝ) := by
  letI : Fact (0 < 2*β) := ⟨mul_pos two_pos hβ⟩
  intro x y hx hy
  obtain ⟨γ,hγ,hRad⟩ := q32_cone_minimal_path_in_radius x y
  let R := max (coneRawRadius x : ℝ) (coneRawRadius y : ℝ)
  let B := {z : ConeRaw (2*β) | (coneRawRadius z : ℝ) ≤ R}
  have hB : IsClosed B := isClosed_le
    (NNReal.continuous_coe.comp coneRawRadius_continuous) continuous_const
  have hA := (coneWedgeSet_isClosed β hβ).inter hB
  have hA' := (q32_coneWedge_reflection_closed β hβ).inter hB
  have hcover : range γ ⊆ (coneWedgeSet β ∩ B) ∪ (q32_coneReflection '' coneWedgeSet β ∩ B) := by
    rintro _ ⟨t,rfl⟩
    have hc : γ t ∈ coneWedgeSet β ∪ q32_coneReflection '' coneWedgeSet β := by
      rw [q32_coneWedge_union_reflection β hβ]; trivial
    exact hc.elim (fun hz => Or.inl ⟨hz,hRad t⟩) (fun hz => Or.inr ⟨hz,hRad t⟩)
  obtain ⟨z,hz,hd⟩ := q32_geodesic_has_minimizing_hinge hA hA'
    ⟨hx,show x ∈ B from by exact le_max_left (coneRawRadius x : ℝ) (coneRawRadius y : ℝ)⟩ ⟨hy,show y ∈ B from by exact le_max_right (coneRawRadius x : ℝ) (coneRawRadius y : ℝ)⟩ γ hcover hγ
  exact ⟨z,⟨hz.1.1,hz.2.1⟩,hd,hz.1.2⟩

#print axioms q32_cone_minimal_path_in_radius
#print axioms q32_cone_hinge_in_radius
end Q32Legacy
