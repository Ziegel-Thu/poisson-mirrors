import Defs

/-!
# Concrete marked Poisson cell construction

An independent Poisson(1) count and an independent infinite sequence of
uniform local positions and marks are sampled in each unit half-open cell.
The first `count` candidates in each cell are active.  The actual marked
counting measure counts these slots with multiplicity; the mirror environment
uses precisely the same active slots and is locally finite for every sample.

Adapted from the authorized read-only `../lean/src/ProbabilityPoissonCells.lean`,
`ProbabilityCountingMeasure.lean`, and `ProbabilityMirrorEnvironment.lean`.
The measure-valued pushforward here is an ambient configuration law.  No
canonical configuration/environment factorization, Poisson counting theorem,
stationarity, rotation invariance, or general position is asserted here.
-/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Classical

namespace Q32.PoissonModel

abbrev Grid := ℤ × ℤ
abbrev Marked := Plane × Inclination

def cell (z : Grid) : Set Plane :=
  {x | (z.1 : ℝ) ≤ x.re ∧ x.re < (z.1 : ℝ) + 1 ∧
       (z.2 : ℝ) ≤ x.im ∧ x.im < (z.2 : ℝ) + 1}

def unitCell : Set Plane := cell (0, 0)

theorem cell_measurable (z : Grid) : MeasurableSet (cell z) := by
  have hre : Measurable (fun x : Plane => x.re) := Complex.continuous_re.measurable
  have him : Measurable (fun x : Plane => x.im) := Complex.continuous_im.measurable
  exact (measurableSet_le measurable_const hre).inter
    ((measurableSet_lt hre measurable_const).inter
      ((measurableSet_le measurable_const him).inter (measurableSet_lt him measurable_const)))

theorem cell_volume (z : Grid) : (volume : Measure Plane) (cell z) = 1 := by
  let B : Set (ℝ × ℝ) := Set.Ico (z.1 : ℝ) ((z.1 : ℝ) + 1) ×ˢ
    Set.Ico (z.2 : ℝ) ((z.2 : ℝ) + 1)
  have hB : MeasurableSet B := measurableSet_Ico.prod measurableSet_Ico
  have he : cell z = Complex.measurableEquivRealProd ⁻¹' B := by
    ext x
    simp [cell, B, and_assoc]
  rw [he, Complex.volume_preserving_equiv_real_prod.measure_preimage hB.nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Ico]

theorem cells_cover : (⋃ z : Grid, cell z) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  apply Set.mem_iUnion.mpr
  refine ⟨(⌊x.re⌋, ⌊x.im⌋), ?_⟩
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _, Int.floor_le _, Int.lt_floor_add_one _⟩

theorem cells_disjoint : Pairwise (fun z w : Grid => Disjoint (cell z) (cell w)) := by
  intro z w hzw
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hfloor (a : Grid) (ha : x ∈ cell a) : (⌊x.re⌋, ⌊x.im⌋) = a := by
    apply Prod.ext
    · exact Int.floor_eq_iff.mpr ⟨ha.1, ha.2.1⟩
    · exact Int.floor_eq_iff.mpr ⟨ha.2.2.1, ha.2.2.2⟩
  exact hzw ((hfloor z hx).symm.trans (hfloor w hy))

theorem unitCell_measurable : MeasurableSet unitCell := cell_measurable _
theorem unitCell_volume : (volume : Measure Plane) unitCell = 1 := cell_volume _

abbrev Local := {x : Plane // x ∈ unitCell}
abbrev Candidate := Local × Inclination
abbrev CellSample := ℕ × (ℕ → Candidate)
abbrev Raw := Grid → CellSample
abbrev Slot := Grid × ℕ

/-- Normalized Lebesgue law on the actual half-open unit square. -/
def localLaw : Measure Local := Measure.comap Subtype.val (volume : Measure Plane)

theorem localLaw_map : Measure.map (Subtype.val : Local → Plane) localLaw =
    (volume : Measure Plane).restrict unitCell := by
  have he := MeasurableEmbedding.subtype_coe unitCell_measurable
  simpa [localLaw] using he.map_comap (volume : Measure Plane)

instance localLaw_probability : IsProbabilityMeasure localLaw := by
  constructor
  have hm := congrArg (fun m : Measure Plane => m Set.univ) localLaw_map
  simpa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    unitCell_volume] using hm

def candidateLaw (μ : Measure Inclination) : Measure Candidate := localLaw.prod μ

instance candidateLaw_probability (μ : Measure Inclination) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (candidateLaw μ) := by
  unfold candidateLaw
  infer_instance

def cellLaw (μ : Measure Inclination) : Measure CellSample :=
  (poissonMeasure 1).prod (Measure.infinitePi (fun _ : ℕ => candidateLaw μ))

instance cellLaw_probability (μ : Measure Inclination) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (cellLaw μ) := by
  unfold cellLaw
  infer_instance

/-- The generative law is a countable independent product over all cells. -/
def rawLaw (μ : Measure Inclination) : Measure Raw :=
  Measure.infinitePi (fun _ : Grid => cellLaw μ)

instance rawLaw_probability (μ : Measure Inclination) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (rawLaw μ) := by
  unfold rawLaw
  infer_instance

def count (ω : Raw) (z : Grid) : ℕ := (ω z).1
def candidate (ω : Raw) (s : Slot) : Candidate := (ω s.1).2 s.2
def gridShift (z : Grid) : Plane := ⟨(z.1 : ℝ), (z.2 : ℝ)⟩
def point (ω : Raw) (s : Slot) : Plane := gridShift s.1 + (candidate ω s).1.val
def mark (ω : Raw) (s : Slot) : Inclination := (candidate ω s).2
def active (ω : Raw) (s : Slot) : Prop := s.2 < count ω s.1

theorem point_mem_cell (ω : Raw) (s : Slot) : point ω s ∈ cell s.1 := by
  have h := (candidate ω s).1.property
  simp only [unitCell, cell, Int.cast_zero, zero_add, Set.mem_setOf_eq] at h
  simp only [point, gridShift, cell, Complex.add_re, Complex.add_im, Set.mem_setOf_eq]
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem measurable_count (z : Grid) : Measurable (fun ω => count ω z) :=
  measurable_fst.comp (measurable_pi_apply z)

theorem measurable_candidate (s : Slot) : Measurable (fun ω => candidate ω s) :=
  (measurable_pi_apply s.2).comp (measurable_snd.comp (measurable_pi_apply s.1))

theorem measurable_point (s : Slot) : Measurable (fun ω => point ω s) := by
  exact measurable_const.add (measurable_subtype_coe.comp (measurable_fst.comp (measurable_candidate s)))

theorem measurable_mark (s : Slot) : Measurable (fun ω => mark ω s) :=
  measurable_snd.comp (measurable_candidate s)

theorem measurableSet_active (s : Slot) : MeasurableSet {ω | active ω s} :=
  measurableSet_lt measurable_const (measurable_count s.1)

/-- A cell count has the Poisson(1) law, and whole cells are independent. -/
theorem rawLaw_count (μ : Measure Inclination) [IsProbabilityMeasure μ] (z : Grid) :
    Measure.map (fun ω => count ω z) (rawLaw μ) = poissonMeasure 1 := by
  exact (measurePreserving_fst.comp
    (measurePreserving_eval_infinitePi (fun _ : Grid => cellLaw μ) z)).map_eq

theorem rawLaw_cells_independent (μ : Measure Inclination) [IsProbabilityMeasure μ] :
    iIndepFun (fun z (ω : Raw) => ω z) (rawLaw μ) := by
  exact iIndepFun_infinitePi (fun _ => measurable_id)

theorem rawLaw_candidateSequence (μ : Measure Inclination) [IsProbabilityMeasure μ] (z : Grid) :
    Measure.map (fun ω : Raw => (ω z).2) (rawLaw μ) =
      Measure.infinitePi (fun _ : ℕ => candidateLaw μ) := by
  exact (measurePreserving_snd.comp
    (measurePreserving_eval_infinitePi (fun _ : Grid => cellLaw μ) z)).map_eq

theorem rawLaw_cell (μ : Measure Inclination) [IsProbabilityMeasure μ] (z : Grid) :
    Measure.map (fun ω : Raw => ω z) (rawLaw μ) = cellLaw μ :=
  (measurePreserving_eval_infinitePi (fun _ : Grid => cellLaw μ) z).map_eq

theorem rawLaw_count_independent_candidates (μ : Measure Inclination)
    [IsProbabilityMeasure μ] (z : Grid) :
    IndepFun (fun ω => count ω z) (fun ω : Raw => (ω z).2) (rawLaw μ) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_count z).aemeasurable
    ((measurable_snd.comp (measurable_pi_apply z)).aemeasurable)).2
  change Measure.map (fun ω : Raw => ω z) (rawLaw μ) = _
  rw [rawLaw_cell, rawLaw_count]
  simp only [Function.comp_def, rawLaw_candidateSequence]
  rfl

theorem rawLaw_candidate (μ : Measure Inclination) [IsProbabilityMeasure μ] (s : Slot) :
    Measure.map (fun ω => candidate ω s) (rawLaw μ) = candidateLaw μ := by
  exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => candidateLaw μ) s.2).comp
    (measurePreserving_snd.comp
      (measurePreserving_eval_infinitePi (fun _ : Grid => cellLaw μ) s.1))).map_eq

theorem rawLaw_candidate_independent_in_cell (μ : Measure Inclination)
    [IsProbabilityMeasure μ] (z : Grid) :
    iIndepFun (fun k ω => candidate ω (z, k)) (rawLaw μ) := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun k => measurable_candidate (z, k))).2
  have h (k : ℕ) : Measure.map (fun ω : Raw => (ω z).2 k) (rawLaw μ) = candidateLaw μ :=
    rawLaw_candidate μ (z, k)
  change Measure.map (fun ω : Raw => (ω z).2) (rawLaw μ) =
    Measure.infinitePi (fun k => Measure.map (fun ω : Raw => (ω z).2 k) (rawLaw μ))
  simp only [h]
  exact rawLaw_candidateSequence μ z

theorem rawLaw_candidate_independent (μ : Measure Inclination)
    [IsProbabilityMeasure μ] :
    iIndepFun (fun s ω => candidate ω s) (rawLaw μ) := by
  apply iIndepFun_uncurry' (fun z k => measurable_candidate (z, k))
  · exact iIndepFun_infinitePi (fun _ => measurable_snd)
  · exact rawLaw_candidate_independent_in_cell μ

theorem finite_active_in_cell (ω : Raw) (z : Grid) :
    {k : ℕ | active ω (z, k)}.Finite := by
  change {k : ℕ | k < count ω z}.Finite
  exact Set.finite_lt_nat _

/-- Counting measure on the real marked space, with multiplicity. -/
def counting (ω : Raw) : Measure Marked :=
  Measure.sum (fun s : Slot =>
    if active ω s then Measure.dirac (point ω s, mark ω s) else 0)

def totalCount (B : Set Marked) (ω : Raw) : ℕ∞ :=
  ∑' s : Slot, if active ω s ∧ (point ω s, mark ω s) ∈ B then 1 else 0

private lemma enat_coe_tsum {I : Type*} (f : I → ℕ∞) :
    ((∑' i, f i : ℕ∞) : ℝ≥0∞) = ∑' i, (f i : ℝ≥0∞) :=
  ENat.isClosedEmbedding_toENNReal.map_tsum f
    (g := ENat.toENNRealRingHom.toAddMonoidHom)

theorem counting_apply (ω : Raw) (B : Set Marked) (hB : MeasurableSet B) :
    counting ω B = (totalCount B ω : ℝ≥0∞) := by
  rw [counting, Measure.sum_apply _ hB, totalCount, enat_coe_tsum]
  apply tsum_congr
  intro s
  by_cases ha : active ω s <;> by_cases hb : (point ω s, mark ω s) ∈ B <;>
    simp [ha, hb, Measure.dirac_apply' _ hB, Set.indicator]

theorem totalCount_measurable (B : Set Marked) (hB : MeasurableSet B) :
    Measurable (totalCount B) := by
  have hemb : MeasurableEmbedding ENat.toENNReal :=
    ⟨ENat.toENNReal_strictMono.injective, measurable_of_countable _,
      fun s _ => ((Set.to_countable s).image ENat.toENNReal).measurableSet⟩
  apply hemb.measurable_comp_iff.mp
  have hm : Measurable (fun ω : Raw => ∑' s : Slot,
      if active ω s ∧ (point ω s, mark ω s) ∈ B then (1 : ℝ≥0∞) else 0) := by
    apply Measurable.tsum
    intro s
    exact Measurable.ite ((measurableSet_active s).inter
      (hB.preimage ((measurable_point s).prodMk (measurable_mark s))))
      measurable_const measurable_const
  convert hm using 1
  funext ω
  rw [Function.comp_apply, totalCount, enat_coe_tsum]
  apply tsum_congr
  intro s
  split_ifs <;> simp

/-- Measurability uses mathlib's evaluation sigma-algebra on `Measure Marked`. -/
theorem measurable_counting : Measurable counting := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp_rw [counting_apply _ B hB]
  exact (measurable_of_countable ENat.toENNReal).comp (totalCount_measurable B hB)

/-- Ambient measure-valued configuration law; it has not been factorized to a
canonical locally finite configuration subtype. -/
def markedPoissonLaw (μ : Measure Inclination) : Measure (Measure Marked) :=
  Measure.map counting (rawLaw μ)

instance markedPoissonLaw_probability (μ : Measure Inclination) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (markedPoissonLaw μ) := by
  unfold markedPoissonLaw
  exact Measure.isProbabilityMeasure_map measurable_counting.aemeasurable

def intensity (μ : Measure Inclination) : Measure Marked := (volume : Measure Plane).prod μ

/-- Index type of the genuine mirrors in the raw sample. -/
abbrev ActiveSlot (ω : Raw) := {s : Slot // active ω s}

def segment (ε : ℝ) (hε : 0 < ε) (ω : Raw) (s : ActiveSlot ω) : Segment where
  center := point ω s.val
  inclination := mark ω s.val
  length := ε
  length_pos := hε

@[simp] theorem segment_center (ε : ℝ) (hε : 0 < ε) (ω : Raw) (s : ActiveSlot ω) :
    (segment ε hε ω s).center = point ω s.val := rfl

@[simp] theorem segment_inclination (ε : ℝ) (hε : 0 < ε) (ω : Raw) (s : ActiveSlot ω) :
    (segment ε hε ω s).inclination = mark ω s.val := rfl

@[simp] theorem segment_length (ε : ℝ) (hε : 0 < ε) (ω : Raw) (s : ActiveSlot ω) :
    (segment ε hε ω s).length = ε := rfl

/-- Every compact plane set intersects only finitely many half-open unit cells. -/
theorem finite_cells_meeting_compact (K : Set Plane) (hK : IsCompact K) :
    {z : Grid | (cell z ∩ K).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  obtain ⟨N, hN⟩ := exists_nat_gt (R + 1)
  let B : Set ℤ := Set.Icc (-(N : ℤ)) (N : ℤ)
  have hB : B.Finite := Set.finite_Icc _ _
  refine (hB.prod hB).subset ?_
  intro z hz
  obtain ⟨x, hxcell, hxK⟩ := hz
  have hxR : ‖x‖ ≤ R := by
    have := hR hxK
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have hre := Complex.abs_re_le_norm x
  have him := Complex.abs_im_le_norm x
  have hxcell' : (z.1 : ℝ) ≤ x.re ∧ x.re < (z.1 : ℝ) + 1 ∧
      (z.2 : ℝ) ≤ x.im ∧ x.im < (z.2 : ℝ) + 1 := hxcell
  change z.1 ∈ B ∧ z.2 ∈ B
  dsimp [B]
  constructor <;> constructor
  · exact_mod_cast (show (-(N : ℤ) : ℝ) ≤ (z.1 : ℝ) by push_cast; linarith [abs_nonneg x.re, neg_le_abs x.re])
  · exact_mod_cast (show (z.1 : ℝ) ≤ ((N : ℤ) : ℝ) by push_cast; linarith [le_abs_self x.re])
  · exact_mod_cast (show (-(N : ℤ) : ℝ) ≤ (z.2 : ℝ) by push_cast; linarith [abs_nonneg x.im, neg_le_abs x.im])
  · exact_mod_cast (show (z.2 : ℝ) ≤ ((N : ℤ) : ℝ) by push_cast; linarith [le_abs_self x.im])

theorem finite_active_points_in_compact (ω : Raw) (K : Set Plane)
    (hK : IsCompact K) : {s : ActiveSlot ω | point ω s.val ∈ K}.Finite := by
  have hgrid := finite_cells_meeting_compact K hK
  have hslots : {s : Slot | active ω s ∧ point ω s ∈ K}.Finite := by
    refine (hgrid.biUnion (fun z _ => (finite_active_in_cell ω z).image
      (fun k => (z, k)))).subset ?_
    intro s hs
    apply Set.mem_iUnion.mpr
    refine ⟨s.1, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact ⟨point ω s, point_mem_cell ω s, hs.2⟩
    · exact ⟨s.2, hs.1, Prod.eta s⟩
  refine (hslots.preimage (f := fun s : ActiveSlot ω => s.val)
    Subtype.val_injective.injOn).subset ?_
  intro s hs
  exact ⟨s.property, hs⟩

/-- The actual marked counting measure has finite mass above every compact
plane set, for every raw sample (including repeated atoms with multiplicity). -/
theorem counting_compact_lt_top (ω : Raw) (K : Set Plane) (hK : IsCompact K) :
    counting ω (K ×ˢ Set.univ) < ⊤ := by
  have hB : MeasurableSet (K ×ˢ (Set.univ : Set Inclination)) :=
    hK.isClosed.measurableSet.prod MeasurableSet.univ
  have hS : {s : Slot | active ω s ∧ point ω s ∈ K}.Finite := by
    have hi := (finite_active_points_in_compact ω K hK).image
      (fun s : ActiveSlot ω => s.val)
    apply hi.subset
    intro s hs
    exact ⟨⟨s, hs.1⟩, hs.2, rfl⟩
  rw [counting, Measure.sum_apply _ hB, tsum_eq_sum (s := hS.toFinset)]
  · apply ENNReal.sum_lt_top.mpr
    intro s hs
    by_cases ha : active ω s <;> by_cases hp : point ω s ∈ K <;>
      simp [ha, hp, Measure.dirac_apply' _ hB, Set.indicator]
  · intro s hs
    have hs' : ¬ (active ω s ∧ point ω s ∈ K) := by simpa using hs
    by_cases ha : active ω s
    · have hp : point ω s ∉ K := fun hp => hs' ⟨ha, hp⟩
      simp [ha, Measure.dirac_apply' _ hB, hp, Set.indicator]
    · simp [ha]

/-- The entire closed mirror lies within half its length of its center. -/
theorem segment_carrier_subset_closedBall (s : Segment) :
    s.carrier ⊆ Metric.closedBall s.center (s.length / 2) := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective s.inclination
  rw [s.carrier_of_angle θ hθ, Q32.carrierAt]
  apply (convex_closedBall s.center (s.length / 2)).segment_subset
  · simp [Metric.mem_closedBall, Q32.endpointMinusAt, Real.norm_eq_abs,
      abs_of_pos s.length_pos]
  · simp [Metric.mem_closedBall, dist_eq_norm, Q32.endpointPlusAt, Real.norm_eq_abs,
      abs_of_pos s.length_pos]

theorem segment_meets_compact_center_near (ε : ℝ) (hε : 0 < ε) (ω : Raw)
    (K : Set Plane) (s : ActiveSlot ω)
    (hs : ((segment ε hε ω s).carrier ∩ K).Nonempty) :
    ∃ x ∈ K, dist (point ω s.val) x ≤ ε / 2 := by
  obtain ⟨x, hxs, hxK⟩ := hs
  refine ⟨x, hxK, ?_⟩
  have hx := segment_carrier_subset_closedBall (segment ε hε ω s) hxs
  simpa [Metric.mem_closedBall, dist_comm] using hx

theorem finite_segments_meeting_compact (ε : ℝ) (hε : 0 < ε) (ω : Raw)
    (K : Set Plane) (hK : IsCompact K) :
    {s : ActiveSlot ω | ((segment ε hε ω s).carrier ∩ K).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  let K' : Set Plane := Metric.closedBall 0 (R + ε / 2)
  have hK' : IsCompact K' := isCompact_closedBall 0 (R + ε / 2)
  refine (finite_active_points_in_compact ω K' hK').subset ?_
  intro s hs
  obtain ⟨x, hxK, hx⟩ := segment_meets_compact_center_near ε hε ω K s hs
  have hxR : dist x (0 : Plane) ≤ R := hR hxK
  change dist (point ω s.val) 0 ≤ R + ε / 2
  linarith [dist_triangle (point ω s.val) x (0 : Plane)]

/-- Real active-slot environment; local finiteness is proved for every sample. -/
def environment (ε : ℝ) (hε : 0 < ε) (ω : Raw) : MirrorEnvironment where
  Index := ActiveSlot ω
  mirror := segment ε hε ω
  locallyFinite := finite_segments_meeting_compact ε hε ω

@[simp] theorem environment_mirror (ε : ℝ) (hε : 0 < ε) (ω : Raw)
    (s : ActiveSlot ω) :
    (environment ε hε ω).mirror s = segment ε hε ω s := rfl

theorem environment_uniformlyBoundedLengths (ε : ℝ) (hε : 0 < ε) (ω : Raw) :
    (environment ε hε ω).UniformlyBoundedLengths := by
  exact ⟨ε, fun _ => le_rfl⟩

#print axioms Q32.PoissonModel.cell_volume
#print axioms Q32.PoissonModel.cells_cover
#print axioms Q32.PoissonModel.cells_disjoint
#print axioms Q32.PoissonModel.localLaw_map
#print axioms Q32.PoissonModel.localLaw_probability
#print axioms Q32.PoissonModel.candidateLaw_probability
#print axioms Q32.PoissonModel.cellLaw_probability
#print axioms Q32.PoissonModel.rawLaw
#print axioms Q32.PoissonModel.rawLaw_probability
#print axioms Q32.PoissonModel.rawLaw_count
#print axioms Q32.PoissonModel.rawLaw_cells_independent
#print axioms Q32.PoissonModel.rawLaw_count_independent_candidates
#print axioms Q32.PoissonModel.rawLaw_candidate_independent
#print axioms Q32.PoissonModel.counting
#print axioms Q32.PoissonModel.counting_apply
#print axioms Q32.PoissonModel.measurable_counting
#print axioms Q32.PoissonModel.markedPoissonLaw
#print axioms Q32.PoissonModel.markedPoissonLaw_probability
#print axioms Q32.PoissonModel.intensity
#print axioms Q32.PoissonModel.finite_cells_meeting_compact
#print axioms Q32.PoissonModel.finite_active_points_in_compact
#print axioms Q32.PoissonModel.counting_compact_lt_top
#print axioms Q32.PoissonModel.segment_carrier_subset_closedBall
#print axioms Q32.PoissonModel.finite_segments_meeting_compact
#print axioms Q32.PoissonModel.environment
#print axioms Q32.PoissonModel.environment_uniformlyBoundedLengths

end Q32.PoissonModel
