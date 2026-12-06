import MirrorDefs

/-! Geometric relations for actual mirror segments. -/

noncomputable section
open Set
namespace Q32Legacy

/-- Nontrivial overlap is a shared closed segment with distinct endpoints. -/
def foundationSegment_Overlap (s t : Segment) : Prop :=
  ∃ x y : Plane, x ≠ y ∧ segment ℝ x y ⊆ s.carrier ∩ t.carrier

/-- The paper's three independent geometric exclusions, without a circular
intersection-in-the-interior or no-parallel-intersection assumption. -/
def foundationSegment_PaperGeneralPosition (E : MirrorEnvironment) : Prop :=
  (∀ i j : E.Index, i ≠ j → ¬ foundationSegment_Overlap (E.mirror i) (E.mirror j)) ∧
  (∀ i j : E.Index, i ≠ j →
    Disjoint (E.mirror i).endpoints (E.mirror j).carrier) ∧
  (∀ i j k : E.Index, i ≠ j → i ≠ k → j ≠ k →
    ∀ x : Plane, ¬ (x ∈ (E.mirror i).carrier ∧
      x ∈ (E.mirror j).carrier ∧ x ∈ (E.mirror k).carrier))

theorem foundationSegment_endpointsAt_ne (c : Plane) (l θ : ℝ) (hl : 0 < l) :
    endpointMinusAt c l θ ≠ endpointPlusAt c l θ := by
  have hu : unitDirection θ ≠ 0 := by
    intro h
    have := norm_unitDirection θ
    simp [h] at this
  have hv : (l / 2) • unitDirection θ ≠ (0 : Plane) :=
    smul_ne_zero (ne_of_gt (by positivity : 0 < l / 2)) hu
  intro h
  apply hv
  have h' : c - (l / 2) • unitDirection θ = c + (l / 2) • unitDirection θ := h
  have := congrArg (fun z : Plane => z - c) h'
  have hh : -((l / 2) • unitDirection θ) = (l / 2) • unitDirection θ := by
    convert this using 1 <;> abel
  have : (2 : ℝ) • ((l / 2) • unitDirection θ) = 0 := by
    simp only [two_smul]
    exact neg_eq_iff_add_eq_zero.mp hh
  exact (smul_eq_zero.mp this).resolve_left (by norm_num)

theorem foundationSegment_carrier_eq (s : Segment) :
    s.carrier = s.endpoints ∪ s.relativeInterior := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective s.inclination
  rw [s.carrier_of_angle θ hθ, s.endpoints_of_angle θ hθ,
    s.relativeInterior_of_angle θ hθ]
  simp only [carrierAt, endpointsAt, interiorAt, ← insert_endpoints_openSegment]
  ext x
  simp [or_assoc]

theorem foundationSegment_mem_relativeInterior (s : Segment) {x : Plane}
    (hx : x ∈ s.carrier) (hne : x ∉ s.endpoints) :
    x ∈ s.relativeInterior := by
  rw [foundationSegment_carrier_eq] at hx
  exact hx.resolve_left hne

theorem foundationSegment_intersection_subset_relativeInterior (s t : Segment)
    (hst : Disjoint s.endpoints t.carrier)
    (hts : Disjoint t.endpoints s.carrier) :
    s.carrier ∩ t.carrier ⊆ s.relativeInterior ∩ t.relativeInterior := by
  intro x ⟨hs, ht⟩
  exact ⟨foundationSegment_mem_relativeInterior s hs (fun he => Set.disjoint_left.mp hst he ht),
    foundationSegment_mem_relativeInterior t ht (fun he => Set.disjoint_left.mp hts he hs)⟩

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

private theorem convex_carrier (s : Segment) : Convex ℝ s.carrier := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective s.inclination
  rw [s.carrier_of_angle θ hθ, carrierAt]
  exact convex_segment _ _

private theorem overlap_of_two (s t : Segment) {x y : Plane} (hxy : x ≠ y)
    (hx : x ∈ s.carrier ∩ t.carrier) (hy : y ∈ s.carrier ∩ t.carrier) :
    foundationSegment_Overlap s t :=
  ⟨x, y, hxy, ((convex_carrier s).inter (convex_carrier t)).segment_subset hx hy⟩

theorem foundationSegment_sameInclination_intersection_iff (s t : Segment)
    (hθ : s.inclination = t.inclination) :
    (s.carrier ∩ t.carrier).Nonempty ↔
      foundationSegment_Overlap s t ∨
      (s.endpoints ∩ t.carrier).Nonempty ∨
      (t.endpoints ∩ s.carrier).Nonempty := by
  constructor
  · rintro ⟨x, hxs, hxt⟩
    by_cases hs : (s.endpoints ∩ t.carrier).Nonempty
    · exact Or.inr (Or.inl hs)
    by_cases ht : (t.endpoints ∩ s.carrier).Nonempty
    · exact Or.inr (Or.inr ht)
    left
    have hxi : x ∈ s.relativeInterior := foundationSegment_mem_relativeInterior s hxs
      (fun h => hs ⟨x, h, hxt⟩)
    have hxj : x ∈ t.relativeInterior := foundationSegment_mem_relativeInterior t hxt
      (fun h => ht ⟨x, h, hxs⟩)
    obtain ⟨θ, hθs⟩ := QuotientAddGroup.mk_surjective s.inclination
    have hθt : (θ : Inclination) = t.inclination := hθs.trans hθ
    rw [s.relativeInterior_of_angle θ hθs, interiorAt_parameter _ _ _ s.length_pos] at hxi
    rw [t.relativeInterior_of_angle θ hθt, interiorAt_parameter _ _ _ t.length_pos] at hxj
    obtain ⟨a, ha, hax⟩ := hxi
    obtain ⟨b, hb, hbx⟩ := hxj
    let d : ℝ := min (s.length / 2 - a) (t.length / 2 - b) / 2
    have hm : 0 < min (s.length / 2 - a) (t.length / 2 - b) :=
      lt_min (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)
    have hd : 0 < d := by dsimp [d]; positivity
    have hda : a + d < s.length / 2 := by
      dsimp [d]; have := min_le_left (s.length / 2 - a) (t.length / 2 - b); linarith
    have hdb : b + d < t.length / 2 := by
      dsimp [d]; have := min_le_right (s.length / 2 - a) (t.length / 2 - b); linarith
    have hu : unitDirection θ ≠ 0 := by
      intro h
      have := norm_unitDirection θ
      simp [h] at this
    have hne : x ≠ x + d • unitDirection θ := by
      intro h
      have : d • unitDirection θ = (0 : Plane) := by
        have hh := congrArg (fun z : Plane => z - x) h
        simpa using hh.symm
      exact (smul_ne_zero (ne_of_gt hd) hu) this
    apply overlap_of_two s t hne ⟨hxs, hxt⟩
    constructor
    · rw [s.carrier_of_angle θ hθs, carrierAt_parameter _ _ _ s.length_pos]
      refine ⟨a + d, ⟨by linarith [ha.1], hda.le⟩, ?_⟩
      change s.center + (a + d) • unitDirection θ = x + d • unitDirection θ
      change s.center + a • unitDirection θ = x at hax
      rw [add_smul, ← add_assoc, hax]
    · rw [t.carrier_of_angle θ hθt, carrierAt_parameter _ _ _ t.length_pos]
      refine ⟨b + d, ⟨by linarith [hb.1], hdb.le⟩, ?_⟩
      change t.center + (b + d) • unitDirection θ = x + d • unitDirection θ
      change t.center + b • unitDirection θ = x at hbx
      rw [add_smul, ← add_assoc, hbx]
  · rintro (⟨x, y, hxy, hsub⟩ | ⟨x, hx, ht⟩ | ⟨x, hx, hs⟩)
    · exact ⟨x, hsub (left_mem_segment ℝ x y)⟩
    · have hsubset : s.endpoints ⊆ s.carrier := by
        rw [foundationSegment_carrier_eq]; exact Set.subset_union_left
      exact ⟨x, hsubset hx, ht⟩
    · have hsubset : t.endpoints ⊆ t.carrier := by
        rw [foundationSegment_carrier_eq]; exact Set.subset_union_left
      exact ⟨x, hs, hsubset hx⟩

theorem foundationSegment_disjoint_iff_no_overlap (s t : Segment)
    (hθ : s.inclination = t.inclination)
    (hst : Disjoint s.endpoints t.carrier)
    (hts : Disjoint t.endpoints s.carrier) :
    Disjoint s.carrier t.carrier ↔ ¬ foundationSegment_Overlap s t := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    foundationSegment_sameInclination_intersection_iff s t hθ]
  have hs : ¬ (s.endpoints ∩ t.carrier).Nonempty := by
    rw [Set.not_nonempty_iff_eq_empty]; exact Set.disjoint_iff_inter_eq_empty.mp hst
  have ht : ¬ (t.endpoints ∩ s.carrier).Nonempty := by
    rw [Set.not_nonempty_iff_eq_empty]; exact Set.disjoint_iff_inter_eq_empty.mp hts
  simp [hs, ht]

private theorem difference_in_direction (s : Segment) (θ : ℝ)
    (hθ : (θ : Inclination) = s.inclination) {x y : Plane}
    (hx : x ∈ s.carrier) (hy : y ∈ s.carrier) :
    ∃ d : ℝ, y - x = d • unitDirection θ := by
  rw [s.carrier_of_angle θ hθ, carrierAt_parameter _ _ _ s.length_pos] at hx hy
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb, hby⟩ := hy
  refine ⟨b - a, ?_⟩
  change s.center + a • unitDirection θ = x at hax
  change s.center + b • unitDirection θ = y at hby
  rw [← hax, ← hby, sub_smul]
  abel

/- A common nonzero direction forces sin (φ - θ) = 0, hence equality in
   the inclination quotient ℝ / πℤ. No parallelism is assumed. -/
private theorem directions_of_smul_eq {θ φ d e : ℝ} (hd : d ≠ 0)
    (h : d • unitDirection θ = e • unitDirection φ) :
    (θ : Inclination) = (φ : Inclination) := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.smul_re, Complex.smul_im, unitDirection, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, sub_zero, add_zero,
    smul_eq_mul] at hre him
  have hd1 := congrArg (fun z : ℝ => z * Real.sin φ) hre
  have hd2 := congrArg (fun z : ℝ => z * Real.cos φ) him
  have hsin : Real.sin (φ - θ) = 0 := by
    rw [Real.sin_sub]
    have hh : d * (Real.sin φ * Real.cos θ - Real.cos φ * Real.sin θ) = 0 := by
      nlinarith [hd1, hd2]
    exact (mul_eq_zero.mp hh).resolve_left hd
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  apply QuotientAddGroup.eq.mpr
  apply AddSubgroup.mem_zmultiples_iff.mpr
  refine ⟨n, ?_⟩
  rw [zsmul_eq_mul]
  linarith

private theorem overlap_inclination_eq (s t : Segment)
    (h : foundationSegment_Overlap s t) : s.inclination = t.inclination := by
  obtain ⟨x, y, hxy, hsub⟩ := h
  have hx := hsub (left_mem_segment ℝ x y)
  have hy := hsub (right_mem_segment ℝ x y)
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective s.inclination
  obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective t.inclination
  obtain ⟨d, hd⟩ := difference_in_direction s θ hθ hx.1 hy.1
  obtain ⟨e, he⟩ := difference_in_direction t φ hφ hx.2 hy.2
  have hdne : d ≠ 0 := by
    intro hz
    rw [hz, zero_smul, sub_eq_zero] at hd
    exact hxy hd.symm
  have hdir : d • unitDirection θ = e • unitDirection φ := hd.symm.trans he
  exact hθ.symm.trans ((directions_of_smul_eq hdne hdir).trans hφ)

theorem foundationSegment_generalPosition_iff_paper (E : MirrorEnvironment) :
    GeneralPosition E ↔ foundationSegment_PaperGeneralPosition E := by
  constructor
  · intro h
    refine ⟨?_, h.endpoints_avoid_others, h.no_triple_intersection⟩
    intro i j hij hoverlap
    obtain ⟨x, y, hxy, hsub⟩ := hoverlap
    have hs : x ∈ (E.mirror i).carrier ∩ (E.mirror j).carrier :=
      hsub (left_mem_segment ℝ x y)
    have hangle : (E.mirror i).inclination = (E.mirror j).inclination :=
      overlap_inclination_eq _ _ ⟨x, y, hxy, hsub⟩
    exact Set.disjoint_left.mp (h.no_parallel_intersection i j hij hangle) hs.1 hs.2
  · rintro ⟨hoverlap, hend, htriple⟩
    refine ⟨?_, hend, htriple, ?_⟩
    · intro i j hij hangle
      exact (foundationSegment_disjoint_iff_no_overlap _ _ hangle
        (hend i j hij) (hend j i (Ne.symm hij))).mpr (hoverlap i j hij)
    · intro i j hij _ x hx hy
      exact foundationSegment_intersection_subset_relativeInterior _ _
        (hend i j hij) (hend j i (Ne.symm hij)) ⟨hx, hy⟩

#print axioms Q32Legacy.foundationSegment_sameInclination_intersection_iff
#print axioms Q32Legacy.foundationSegment_disjoint_iff_no_overlap
#print axioms Q32Legacy.foundationSegment_generalPosition_iff_paper
#print axioms Q32Legacy.foundationSegment_endpointsAt_ne
#print axioms Q32Legacy.foundationSegment_carrier_eq
#print axioms Q32Legacy.foundationSegment_mem_relativeInterior
#print axioms Q32Legacy.foundationSegment_intersection_subset_relativeInterior

end Q32Legacy
