import ConfigurationEventIncidence

/-! Configuration vacancy is the union of rational open balls whose corresponding
closed ball is hit by zero mass. The construction applies to arbitrary measures;
only the raw counting configurations are identified with the mirror environment. -/

noncomputable section

open Set MeasureTheory
open Q32.SegmentIncidence Q32.ConfigurationEventIncidence
open Q32.PoissonModel

namespace Q32.ConfigurationEventObstacle

abbrev Marked := Q32.PoissonModel.Marked
abbrev Config := Measure Marked

/-- Intersection-local finiteness closes the complete mirror union. -/
theorem isOpen_vacant (E : MirrorEnvironment) : IsOpen E.vacant := by
  have hf : LocallyFinite (fun i : E.Index => (E.mirror i).carrier) := by
    intro x
    exact ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one,
      E.locallyFinite (Metric.closedBall x 1) (isCompact_closedBall x 1)⟩
  exact (hf.isClosed_iUnion (fun i => (E.mirror i).isClosed_carrier)).isOpen_compl

/-- Whether the genuine segment hits the specified closed ball. -/
def ballHit (ε : ℝ) (hε : 0 < ε) (c : Plane) (r : ℝ) (p : Marked) : Prop :=
  ((segmentAt ε hε p).carrier ∩ Metric.closedBall c r).Nonempty

/-- Closedness in a real-angle parameter, using a compact interval of witnesses. -/
private theorem closed_real_ballHit (ε : ℝ) (c : Plane) (r : ℝ) :
    IsClosed {q : Plane × ℝ | ∃ t ∈ Icc (-ε / 2) (ε / 2),
      dist (q.1 + t • unitDirection q.2) c ≤ r} := by
  let K := {t : ℝ // t ∈ Icc (-ε / 2) (ε / 2)}
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let S : Set ((Plane × ℝ) × K) :=
    {q | dist (q.1.1 + (q.2 : ℝ) • unitDirection q.1.2) c ≤ r}
  have hS : IsClosed S := by
    apply isClosed_le _ continuous_const
    exact (continuous_fst.fst.add
      (continuous_subtype_val.comp continuous_snd |>.smul
        (continuous_unitDirection.comp continuous_fst.snd))).dist continuous_const
  have hproj := isClosedMap_fst_of_compactSpace S hS
  convert hproj using 1
  ext q
  simp only [mem_setOf_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right, S, K,
    Subtype.exists]
  constructor
  · rintro ⟨t, ht, heq⟩; exact ⟨t, ht, heq⟩
  · rintro ⟨t, ht, heq⟩; exact ⟨t, ht, heq⟩

/-- The actual closed-ball hit event is Borel for each fixed ball. -/
theorem measurableSet_ballHit (ε : ℝ) (hε : 0 < ε) (c : Plane) (r : ℝ) :
    MeasurableSet {p : Marked | ballHit ε hε c r p} := by
  let f : Marked → Plane × ℝ := fun p => (p.1, angleRep p.2)
  have hf : Measurable f := measurable_fst.prodMk (measurable_angleRep.comp measurable_snd)
  have heq : {p : Marked | ballHit ε hε c r p} =
      f ⁻¹' {q : Plane × ℝ | ∃ t ∈ Icc (-ε / 2) (ε / 2),
        dist (q.1 + t • unitDirection q.2) c ≤ r} := by
    ext p
    simp only [mem_setOf_eq, mem_preimage, f]
    constructor
    · rintro ⟨x, hx, hxc⟩
      obtain ⟨t, ht, heq⟩ := (incident_iff_parameter ε hε p x).mp hx
      exact ⟨t, ht, by rw [heq]; exact hxc⟩
    · rintro ⟨t, ht, htc⟩
      exact ⟨_, (incident_iff_parameter ε hε p _).mpr ⟨t, ht, rfl⟩, htc⟩
  rw [heq]
  exact (closed_real_ballHit ε c r).measurableSet.preimage hf

/-- Rational centers and strictly positive rational radii. -/
abbrev RationalBall := (ℚ × ℚ) × {r : ℚ // 0 < r}

def rationalCenter (q : ℚ × ℚ) : Plane := ⟨(q.1 : ℝ), (q.2 : ℝ)⟩
def ballCenter (b : RationalBall) : Plane := rationalCenter b.1
def ballRadius (b : RationalBall) : ℝ := (b.2.val : ℝ)

/-- Rational complex coordinates are dense in the actual Euclidean plane. -/
theorem rationalCenter_dense : DenseRange rationalCenter := by
  have hp : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  let he := Complex.equivRealProdCLM.symm.toHomeomorph
  have hd := he.surjective.denseRange.comp hp he.continuous
  have heq : (he ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) = rationalCenter := by
    funext ⟨a, b⟩
    apply Complex.ext <;> simp [he, Complex.equivRealProdCLM_symm_apply, rationalCenter]
  rw [heq] at hd
  exact hd

/-- A rational open ball around a point has its entire closed ball inside any
open neighborhood. Its radius is strictly positive by construction. -/
theorem exists_rationalBall_closedBall_subset {U : Set Plane} (hU : IsOpen U)
    {x : Plane} (hx : x ∈ U) :
    ∃ b : RationalBall, x ∈ Metric.ball (ballCenter b) (ballRadius b) ∧
      Metric.closedBall (ballCenter b) (ballRadius b) ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨q, hq⟩ := rationalCenter_dense.exists_dist_lt x (show 0 < ε / 4 by positivity)
  have hbound : dist x (rationalCenter q) < ε / 2 := by linarith
  obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn hbound
  have hr : (0 : ℚ) < r := Rat.cast_pos.mp (lt_of_le_of_lt dist_nonneg hr₁)
  refine ⟨⟨q, ⟨r, hr⟩⟩, ?_, ?_⟩
  · exact hr₁
  · apply Set.Subset.trans ?_ hεU
    apply Metric.closedBall_subset_ball'
    change (r : ℝ) + dist (rationalCenter q) x < ε
    rw [dist_comm]
    linarith

def clearBall (ε : ℝ) (hε : 0 < ε) (ξ : Config) (b : RationalBall) : Prop :=
  ξ {p | ballHit ε hε (ballCenter b) (ballRadius b) p} = 0

def configurationVacant (ε : ℝ) (hε : 0 < ε) (ξ : Config) : Set Plane :=
  {x | ∃ b : RationalBall, clearBall ε hε ξ b ∧ x ∈ Metric.ball (ballCenter b) (ballRadius b)}

def configurationObstacle (ε : ℝ) (hε : 0 < ε) (ξ : Config) : Set Plane :=
  (configurationVacant ε hε ξ)ᶜ

theorem isOpen_configurationVacant (ε : ℝ) (hε : 0 < ε) (ξ : Config) :
    IsOpen (configurationVacant ε hε ξ) := by
  have heq : configurationVacant ε hε ξ =
      ⋃ (b : RationalBall) (_ : clearBall ε hε ξ b), Metric.ball (ballCenter b) (ballRadius b) := by
    ext x
    simp [configurationVacant]
  rw [heq]
  exact isOpen_iUnion fun b => isOpen_iUnion fun _ => Metric.isOpen_ball

theorem isClosed_configurationObstacle (ε : ℝ) (hε : 0 < ε) (ξ : Config) :
    IsClosed (configurationObstacle ε hε ξ) :=
  (isOpen_configurationVacant ε hε ξ).isClosed_compl

/-- For a fixed rational ball the Giry evaluation event is measurable. -/
theorem measurableSet_clearBall (ε : ℝ) (hε : 0 < ε) (b : RationalBall) :
    MeasurableSet {ξ : Config | clearBall ε hε ξ b} := by
  exact measurableSet_eq_fun (Measure.measurable_coe (measurableSet_ballHit ε hε _ _))
    measurable_const

/-- Joint membership is Borel, by countably many fixed evaluation maps. -/
theorem measurableSet_configurationVacant (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {q : Config × Plane | q.2 ∈ configurationVacant ε hε q.1} := by
  have heq : {q : Config × Plane | q.2 ∈ configurationVacant ε hε q.1} =
      ⋃ b : RationalBall, {q | clearBall ε hε q.1 b} ∩
        {q | q.2 ∈ Metric.ball (ballCenter b) (ballRadius b)} := by
    ext q
    simp [configurationVacant]
  rw [heq]
  apply MeasurableSet.iUnion
  intro b
  exact ((measurableSet_clearBall ε hε b).preimage measurable_fst).inter
    (Metric.isOpen_ball.measurableSet.preimage measurable_snd)

theorem measurableSet_configurationObstacle (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {q : Config × Plane | q.2 ∈ configurationObstacle ε hε q.1} := by
  exact (measurableSet_configurationVacant ε hε).compl

/-- For an actual counting configuration, zero mass means no active mirror hits. -/
theorem clearBall_counting_iff (ω : Raw) (ε : ℝ) (hε : 0 < ε)
    (b : RationalBall) :
    clearBall ε hε (counting ω) b ↔
      ∀ s : Slot, active ω s →
        ¬ ballHit ε hε (ballCenter b) (ballRadius b) (point ω s, mark ω s) := by
  exact Q32.ConfigurationEventIncidence.counting_eq_zero_iff ω _
    (measurableSet_ballHit ε hε _ _)

/-- Every clear open ball is contained in the genuine raw vacant set. -/
theorem configurationVacant_counting_subset (ω : Raw) (ε : ℝ) (hε : 0 < ε) :
    configurationVacant ε hε (counting ω) ⊆ (environment ε hε ω).vacant := by
  intro x hx
  obtain ⟨b, hb, hxball⟩ := hx
  change x ∉ (environment ε hε ω).mirrors
  intro hxmirror
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hxmirror
  have hnot := (clearBall_counting_iff ω ε hε b).mp hb s.val s.property
  apply hnot
  refine ⟨x, ?_, Metric.ball_subset_closedBall hxball⟩
  exact hs

/-- Local finiteness closes the actual mirror union; a small rational closed
ball in its open complement has zero actual counting mass. -/
theorem vacant_subset_configurationVacant_counting (ω : Raw) (ε : ℝ) (hε : 0 < ε) :
    (environment ε hε ω).vacant ⊆ configurationVacant ε hε (counting ω) := by
  intro x hx
  obtain ⟨b, hxb, hb⟩ := exists_rationalBall_closedBall_subset
    (isOpen_vacant (environment ε hε ω)) hx
  refine ⟨b, ?_, hxb⟩
  apply (clearBall_counting_iff ω ε hε b).mpr
  intro s hs
  rintro ⟨y, hys, hyb⟩
  have hyvac := hb hyb
  change y ∉ (environment ε hε ω).mirrors at hyvac
  apply hyvac
  exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hys⟩

/-- Exact equality for every raw sample, without an almost-everywhere restriction. -/
theorem configurationVacant_counting (ω : Raw) (ε : ℝ) (hε : 0 < ε) :
    configurationVacant ε hε (counting ω) = (environment ε hε ω).vacant :=
  Set.Subset.antisymm (configurationVacant_counting_subset ω ε hε)
    (vacant_subset_configurationVacant_counting ω ε hε)

/-- The corresponding obstacle is precisely the genuine union of mirrors. -/
theorem configurationObstacle_counting (ω : Raw) (ε : ℝ) (hε : 0 < ε) :
    configurationObstacle ε hε (counting ω) = (environment ε hε ω).mirrors := by
  rw [configurationObstacle, configurationVacant_counting]
  exact compl_compl _

#print axioms ballHit
#print axioms measurableSet_ballHit
#print axioms RationalBall
#print axioms rationalCenter
#print axioms ballCenter
#print axioms ballRadius
#print axioms rationalCenter_dense
#print axioms exists_rationalBall_closedBall_subset
#print axioms clearBall
#print axioms configurationVacant
#print axioms configurationObstacle
#print axioms isOpen_configurationVacant
#print axioms isClosed_configurationObstacle
#print axioms measurableSet_clearBall
#print axioms measurableSet_configurationVacant
#print axioms measurableSet_configurationObstacle
#print axioms clearBall_counting_iff
#print axioms configurationVacant_counting_subset
#print axioms vacant_subset_configurationVacant_counting
#print axioms configurationVacant_counting
#print axioms configurationObstacle_counting

end Q32.ConfigurationEventObstacle
