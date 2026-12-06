import FoundationSegmentGeometry
import ProbabilitySegmentIncidence

/-! Geometry of two nondegenerate mirror segments. -/
noncomputable section
open Set MeasureTheory
open Q32.SegmentIncidence
namespace Q32.PairDegeneracy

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

/-- Nontrivial common subsegments have the same unoriented inclination. -/
theorem overlap_inclination_eq (s t : Segment)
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

/-- If parallel mirrors meet then the first centre lies in the segment,
centred at the second centre, whose length is the sum of their lengths. -/
theorem center_mem_sum_carrier_of_intersection (s t : Segment) (θ : ℝ)
    (hs : (θ : Inclination) = s.inclination)
    (ht : (θ : Inclination) = t.inclination)
    (h : (s.carrier ∩ t.carrier).Nonempty) :
    s.center ∈ carrierAt t.center (s.length + t.length) θ := by
  obtain ⟨x, hxs, hxt⟩ := h
  rw [s.carrier_of_angle θ hs, carrierAt_parameter _ _ _ s.length_pos] at hxs
  rw [t.carrier_of_angle θ ht, carrierAt_parameter _ _ _ t.length_pos] at hxt
  obtain ⟨a, ha, hax⟩ := hxs
  obtain ⟨b, hb, hbx⟩ := hxt
  rw [carrierAt_parameter _ _ _ (by linarith [s.length_pos, t.length_pos])]
  refine ⟨b - a, ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩, ?_⟩
  change s.center + a • unitDirection θ = x at hax
  change t.center + b • unitDirection θ = x at hbx
  change t.center + (b - a) • unitDirection θ = s.center
  rw [sub_smul]
  calc
    t.center + (b • unitDirection θ - a • unitDirection θ) =
        (t.center + b • unitDirection θ) - a • unitDirection θ := by abel
    _ = s.center := by rw [hbx, ← hax]; abel

/-- An endpoint description of common nondegenerate subsegments. -/
private def endpointSegmentsOverlap (z : (Plane × Plane) × (Plane × Plane)) : Prop :=
  ∃ x y : Plane, x ≠ y ∧
    segment ℝ x y ⊆ segment ℝ z.1.1 z.1.2 ∩ segment ℝ z.2.1 z.2.2

private abbrev EndpointData := (Plane × Plane) × (Plane × Plane)
private abbrev UnitInterval := {r : ℝ // r ∈ Icc (0 : ℝ) 1}
private abbrev OverlapWitness := (UnitInterval × UnitInterval) × (UnitInterval × UnitInterval)

private def pointOn (ab : Plane × Plane) (r : UnitInterval) : Plane :=
  (1 - (r : ℝ)) • ab.1 + (r : ℝ) • ab.2

private theorem pointOn_mem (ab : Plane × Plane) (r : UnitInterval) :
    pointOn ab r ∈ segment ℝ ab.1 ab.2 := by
  rw [segment_eq_image]
  exact ⟨r, r.property, rfl⟩

private theorem exists_pointOn (ab : Plane × Plane) {x : Plane}
    (hx : x ∈ segment ℝ ab.1 ab.2) : ∃ r : UnitInterval, pointOn ab r = x := by
  rw [segment_eq_image] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  exact ⟨⟨r, hr⟩, rfl⟩

private def overlapWitnessSet (n : ℕ) : Set (EndpointData × OverlapWitness) :=
  {v | pointOn v.1.1 v.2.1.1 = pointOn v.1.2 v.2.2.1 ∧
       pointOn v.1.1 v.2.1.2 = pointOn v.1.2 v.2.2.2 ∧
       1 / ((n : ℝ) + 1) ≤ ‖pointOn v.1.1 v.2.1.1 - pointOn v.1.1 v.2.1.2‖}

private theorem continuous_pointOn : Continuous (fun v : (Plane × Plane) × UnitInterval =>
    pointOn v.1 v.2) := by
  unfold pointOn
  fun_prop

private theorem isClosed_overlapWitnessSet (n : ℕ) : IsClosed (overlapWitnessSet n) := by
  have hp₁ : Continuous (fun v : EndpointData × OverlapWitness => pointOn v.1.1 v.2.1.1) := by
    unfold pointOn; fun_prop
  have hp₂ : Continuous (fun v : EndpointData × OverlapWitness => pointOn v.1.1 v.2.1.2) := by
    unfold pointOn; fun_prop
  have hq₁ : Continuous (fun v : EndpointData × OverlapWitness => pointOn v.1.2 v.2.2.1) := by
    unfold pointOn; fun_prop
  have hq₂ : Continuous (fun v : EndpointData × OverlapWitness => pointOn v.1.2 v.2.2.2) := by
    unfold pointOn; fun_prop
  exact (isClosed_eq hp₁ hq₁).inter
    ((isClosed_eq hp₂ hq₂).inter (isClosed_le continuous_const (hp₁.sub hp₂).norm))

private def overlapProjection (n : ℕ) : Set EndpointData :=
  Prod.fst '' overlapWitnessSet n

private theorem isClosed_overlapProjection (n : ℕ) : IsClosed (overlapProjection n) := by
  letI : CompactSpace UnitInterval := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isClosedMap_fst_of_compactSpace _ (isClosed_overlapWitnessSet n)

private theorem endpointSegmentsOverlap_iff (z : EndpointData) :
    endpointSegmentsOverlap z ↔ ∃ n, z ∈ overlapProjection n := by
  constructor
  · rintro ⟨x, y, hxy, hseg⟩
    have hx := hseg (left_mem_segment ℝ x y)
    have hy := hseg (right_mem_segment ℝ x y)
    obtain ⟨a, ha⟩ := exists_pointOn z.1 hx.1
    obtain ⟨b, hb⟩ := exists_pointOn z.1 hy.1
    obtain ⟨c, hc⟩ := exists_pointOn z.2 hx.2
    obtain ⟨d, hd⟩ := exists_pointOn z.2 hy.2
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    refine ⟨n, ⟨⟨z, ((a,b),(c,d))⟩, ?_, rfl⟩⟩
    change pointOn z.1 a = pointOn z.2 c ∧ pointOn z.1 b = pointOn z.2 d ∧
      1 / ((n : ℝ) + 1) ≤ ‖pointOn z.1 a - pointOn z.1 b‖
    rw [ha, hb, hc, hd]
    exact ⟨rfl, rfl, hn.le⟩
  · rintro ⟨n, ⟨⟨z', w⟩, hw, hz⟩⟩
    change z' = z at hz
    subst z'
    rcases w with ⟨⟨a,b⟩,⟨c,d⟩⟩
    change pointOn z.1 a = pointOn z.2 c ∧ pointOn z.1 b = pointOn z.2 d ∧
      1 / ((n : ℝ) + 1) ≤ ‖pointOn z.1 a - pointOn z.1 b‖ at hw
    refine ⟨pointOn z.1 a, pointOn z.1 b, ?_, ?_⟩
    · intro heq
      have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [heq, sub_self, norm_zero] at hw
      exact (not_lt_of_ge hw.2.2) hp
    · have h₁ : Convex ℝ (segment ℝ z.1.1 z.1.2) := convex_segment _ _
      have h₂ : Convex ℝ (segment ℝ z.2.1 z.2.2) := convex_segment _ _
      apply (h₁.inter h₂).segment_subset
      · exact ⟨pointOn_mem z.1 a, by rw [hw.1]; exact pointOn_mem z.2 c⟩
      · exact ⟨pointOn_mem z.1 b, by rw [hw.2.1]; exact pointOn_mem z.2 d⟩

/-- The endpoint-parameterized overlap relation is Borel, including all
parallel, coincident, and transverse cases. -/
private theorem measurableSet_endpointSegmentsOverlap :
    MeasurableSet {z : EndpointData | endpointSegmentsOverlap z} := by
  have heq : {z : EndpointData | endpointSegmentsOverlap z} =
      ⋃ n : ℕ, overlapProjection n := by
    ext z
    simp only [mem_setOf_eq, mem_iUnion]
    exact endpointSegmentsOverlap_iff z
  rw [heq]
  exact MeasurableSet.iUnion (fun n => (isClosed_overlapProjection n).measurableSet)

/-- One of the first mirror's endpoints lies on the second mirror. -/
def endpointHit (ε : ℝ) (hε : 0 < ε) (p q : Marked) : Prop :=
  ((segmentAt ε hε p).endpoints ∩ (segmentAt ε hε q).carrier).Nonempty

/-- The two actual carriers share a nondegenerate closed segment. -/
def overlap (ε : ℝ) (hε : 0 < ε) (p q : Marked) : Prop :=
  foundationSegment_Overlap (segmentAt ε hε p) (segmentAt ε hε q)

/-- The endpoint exclusions in both directions, or nontrivial overlap. -/
def pairBad (ε : ℝ) (hε : 0 < ε) (p q : Marked) : Prop :=
  endpointHit ε hε p q ∨ endpointHit ε hε q p ∨ overlap ε hε p q

private theorem carrier_segmentAt (ε : ℝ) (hε : 0 < ε) (p : Marked) :
    (segmentAt ε hε p).carrier =
      segment ℝ (endpointMinus ε p) (endpointPlus ε p) := by
  rw [Segment.carrier_of_angle _ (angleRep p.2) (coe_angleRep p.2)]
  rfl

private theorem endpointHit_iff (ε : ℝ) (hε : 0 < ε) (p q : Marked) :
    endpointHit ε hε p q ↔
      incident ε hε q (endpointMinus ε p) ∨ incident ε hε q (endpointPlus ε p) := by
  simp [endpointHit, endpoints_segmentAt, incident, Set.Nonempty]

/-- The endpoint-on-carrier event is jointly measurable in the two marks. -/
theorem measurableSet_endpointHit (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {pq : Marked × Marked | endpointHit ε hε pq.1 pq.2} := by
  have h₁ : Measurable (fun pq : Marked × Marked => (pq.2, endpointMinus ε pq.1)) :=
    measurable_snd.prodMk ((measurable_endpointMinus ε).comp measurable_fst)
  have h₂ : Measurable (fun pq : Marked × Marked => (pq.2, endpointPlus ε pq.1)) :=
    measurable_snd.prodMk ((measurable_endpointPlus ε).comp measurable_fst)
  have heq : {pq : Marked × Marked | endpointHit ε hε pq.1 pq.2} =
      (fun pq : Marked × Marked => (pq.2, endpointMinus ε pq.1)) ⁻¹'
        {q : Marked × Plane | incident ε hε q.1 q.2} ∪
      (fun pq : Marked × Marked => (pq.2, endpointPlus ε pq.1)) ⁻¹'
        {q : Marked × Plane | incident ε hε q.1 q.2} := by
    ext pq
    exact endpointHit_iff ε hε pq.1 pq.2
  rw [heq]
  exact ((measurableSet_incident_joint ε hε).preimage h₁).union
    ((measurableSet_incident_joint ε hε).preimage h₂)

/-- The true nondegenerate overlap event is jointly measurable. -/
theorem measurableSet_overlap (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {pq : Marked × Marked | overlap ε hε pq.1 pq.2} := by
  let f : Marked × Marked → EndpointData := fun pq =>
    ((endpointMinus ε pq.1, endpointPlus ε pq.1),
     (endpointMinus ε pq.2, endpointPlus ε pq.2))
  have hf : Measurable f :=
    (((measurable_endpointMinus ε).comp measurable_fst).prodMk
      ((measurable_endpointPlus ε).comp measurable_fst)).prodMk
    (((measurable_endpointMinus ε).comp measurable_snd).prodMk
      ((measurable_endpointPlus ε).comp measurable_snd))
  have heq : {pq : Marked × Marked | overlap ε hε pq.1 pq.2} =
      f ⁻¹' {z : EndpointData | endpointSegmentsOverlap z} := by
    ext pq
    simp only [mem_setOf_eq, mem_preimage, overlap, foundationSegment_Overlap,
      endpointSegmentsOverlap, f]
    rw [carrier_segmentAt ε hε pq.1, carrier_segmentAt ε hε pq.2]
  rw [heq]
  exact measurableSet_endpointSegmentsOverlap.preimage hf

/-- The union of both endpoint hits and nontrivial overlap is measurable. -/
theorem measurableSet_pairBad (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {pq : Marked × Marked | pairBad ε hε pq.1 pq.2} := by
  have hswap : MeasurableSet {pq : Marked × Marked | endpointHit ε hε pq.2 pq.1} :=
    (measurableSet_endpointHit ε hε).preimage measurable_swap
  change MeasurableSet ({pq : Marked × Marked | endpointHit ε hε pq.1 pq.2} ∪
    ({pq : Marked × Marked | endpointHit ε hε pq.2 pq.1} ∪
     {pq : Marked × Marked | overlap ε hε pq.1 pq.2}))
  exact (measurableSet_endpointHit ε hε).union (hswap.union (measurableSet_overlap ε hε))

private theorem measurable_fixed_centers (ε : ℝ) (hε : 0 < ε) (a b : Inclination) :
    MeasurableSet {v : Plane × Plane | endpointHit ε hε (v.1,a) (v.2,b)} := by
  exact (measurableSet_endpointHit ε hε).preimage
    ((measurable_fst.prodMk measurable_const).prodMk (measurable_snd.prodMk measurable_const))

/-- For any fixed two inclinations, endpoint-hit pairs have zero product area. -/
theorem volume_endpointHit_fixed_angles (ε : ℝ) (hε : 0 < ε) (a b : Inclination) :
    ((volume : Measure Plane).prod volume)
      {v : Plane × Plane | endpointHit ε hε (v.1,a) (v.2,b)} = 0 := by
  apply Measure.measure_prod_null_of_ae_null (measurable_fixed_centers ε hε a b)
  apply Filter.Eventually.of_forall
  intro c
  change (volume : Measure Plane) {d | endpointHit ε hε (c,a) (d,b)} = 0
  have h₁ := volume_incident_fixed_angle ε hε b (endpointMinus ε (c,a))
  have h₂ := volume_incident_fixed_angle ε hε b (endpointPlus ε (c,a))
  apply measure_mono_null _ (measure_union_null h₁ h₂)
  intro d hd
  exact (endpointHit_iff ε hε (c,a) (d,b)).mp hd

private theorem measurable_overlap_fixed_centers (ε : ℝ) (hε : 0 < ε)
    (a b : Inclination) :
    MeasurableSet {v : Plane × Plane | overlap ε hε (v.1,a) (v.2,b)} := by
  let f : Plane × Plane → Marked × Marked := fun v => ((v.1, a), (v.2, b))
  have hf : Measurable f :=
    (measurable_fst.prodMk measurable_const).prodMk (measurable_snd.prodMk measurable_const)
  change MeasurableSet (f ⁻¹' {pq : Marked × Marked | overlap ε hε pq.1 pq.2})
  exact (measurableSet_overlap ε hε).preimage hf

/-- For arbitrary inclinations, including equal inclinations, the set of
centre pairs with nontrivial overlap has product area zero. -/
theorem volume_overlap_fixed_angles (ε : ℝ) (hε : 0 < ε) (a b : Inclination) :
    ((volume : Measure Plane).prod volume)
      {v : Plane × Plane | overlap ε hε (v.1,a) (v.2,b)} = 0 := by
  by_cases hab : a = b
  · subst b
    apply Measure.measure_prod_null_of_ae_null (measurable_overlap_fixed_centers ε hε a a)
    apply Filter.Eventually.of_forall
    intro c
    change (volume : Measure Plane) {d | overlap ε hε (c,a) (d,a)} = 0
    have hε' : 0 < ε + ε := by linarith
    have hnull := volume_incident_fixed_angle (ε + ε) hε' a c
    apply measure_mono_null _ hnull
    intro d hd
    have hinter : ((segmentAt ε hε (c,a)).carrier ∩
        (segmentAt ε hε (d,a)).carrier).Nonempty := by
      obtain ⟨x,y,hxy,hseg⟩ := hd
      exact ⟨x, hseg (left_mem_segment ℝ x y)⟩
    have hc := center_mem_sum_carrier_of_intersection
      (segmentAt ε hε (c,a)) (segmentAt ε hε (d,a)) (angleRep a)
      (coe_angleRep a) (coe_angleRep a) hinter
    change c ∈ carrierAt d (ε + ε) (angleRep a) at hc
    change c ∈ (segmentAt (ε + ε) hε' (d,a)).carrier
    rw [Segment.carrier_of_angle _ (angleRep a) (coe_angleRep a)]
    exact hc
  · have hempty : {v : Plane × Plane | overlap ε hε (v.1,a) (v.2,b)} = ∅ := by
      ext v
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro hv
      have heq := overlap_inclination_eq (segmentAt ε hε (v.1,a))
        (segmentAt ε hε (v.2,b)) hv
      exact hab heq
    rw [hempty, measure_empty]

/-- All two-mirror bad configurations have null centre-pair area at
any fixed inclinations, without excluding equal angles. -/
theorem volume_pairBad_fixed_angles (ε : ℝ) (hε : 0 < ε) (a b : Inclination) :
    ((volume : Measure Plane).prod volume)
      {v : Plane × Plane | pairBad ε hε (v.1,a) (v.2,b)} = 0 := by
  have hrev : ((volume : Measure Plane).prod volume)
      {v : Plane × Plane | endpointHit ε hε (v.2,b) (v.1,a)} = 0 := by
    have hpre : ((volume : Measure Plane).prod volume)
        (Prod.swap ⁻¹' {v : Plane × Plane | endpointHit ε hε (v.1,b) (v.2,a)}) = 0 := by
      rw [← Measure.map_apply measurable_swap (measurable_fixed_centers ε hε b a),
        Measure.prod_swap]
      exact volume_endpointHit_fixed_angles ε hε b a
    exact hpre
  change ((volume : Measure Plane).prod volume)
    ({v : Plane × Plane | endpointHit ε hε (v.1,a) (v.2,b)} ∪
      ({v : Plane × Plane | endpointHit ε hε (v.2,b) (v.1,a)} ∪
       {v : Plane × Plane | overlap ε hε (v.1,a) (v.2,b)})) = 0
  exact measure_union_null (volume_endpointHit_fixed_angles ε hε a b)
    (measure_union_null hrev (volume_overlap_fixed_angles ε hε a b))

#print axioms Q32.PairDegeneracy.endpointHit
#print axioms Q32.PairDegeneracy.overlap
#print axioms Q32.PairDegeneracy.pairBad
#print axioms Q32.PairDegeneracy.measurableSet_endpointHit
#print axioms Q32.PairDegeneracy.measurableSet_overlap
#print axioms Q32.PairDegeneracy.measurableSet_pairBad
#print axioms Q32.PairDegeneracy.volume_endpointHit_fixed_angles
#print axioms Q32.PairDegeneracy.volume_overlap_fixed_angles
#print axioms Q32.PairDegeneracy.volume_pairBad_fixed_angles

end Q32.PairDegeneracy
