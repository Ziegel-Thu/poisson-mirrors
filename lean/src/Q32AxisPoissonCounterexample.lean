import Q32AxisPoissonOccupancy
import Q32AxisStripTrap

/-! The actual horizontal–vertical counterexample of §5, for every positive
mirror length. The empty-strip argument uses the marked Poisson count law,
not a lattice proxy or an independence assertion about the raw trajectories. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Q32
open PoissonModel

local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

def verticalMark : Inclination := ((Real.pi / 2 : ℝ) : Inclination)

theorem verticalMark_ne_zero : verticalMark ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff Real.pi).mp h
  rw [zsmul_eq_mul] at hk
  have he : ((k : ℝ) - 1/2) * Real.pi = 0 := by
    linear_combination hk
  have hkhalf : (k : ℝ) = 1/2 := by
    rcases mul_eq_zero.mp he with hh | hh
    · linarith
    · exact (ne_of_gt Real.pi_pos hh).elim
  have h0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith)
  have h1 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < (1 : ℝ) by linarith)
  omega

def axisMarkLaw : Measure Inclination :=
  (1/2 : ℝ≥0∞) • Measure.dirac 0 + (1/2 : ℝ≥0∞) • Measure.dirac verticalMark

instance axisMarkLaw_probability : IsProbabilityMeasure axisMarkLaw := by
  constructor
  norm_num [axisMarkLaw, Measure.add_apply, Measure.smul_apply, ENNReal.inv_two_add_inv_two]

theorem axisMarkLaw_vertical : axisMarkLaw {verticalMark} = 1/2 := by
  simp [axisMarkLaw, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply',
    measurableSet_singleton, Ne.symm verticalMark_ne_zero]

private theorem ae_axis_candidate_geometry :
    ∀ᵐ ω ∂rawLaw axisMarkLaw, ∀ s : Slot,
      (mark ω s = 0 ∨ mark ω s = verticalMark) ∧ (point ω s).im ≠ 0 := by
  apply ae_all_iff.mpr
  intro s
  apply Filter.Eventually.and
  · rw [ae_iff]
    let J : Set Inclination := ({0, verticalMark} : Set Inclination)ᶜ
    have hJ : MeasurableSet J := ((measurableSet_singleton _).insert _).compl
    have hm : axisMarkLaw J = 0 := by
      simp [J, axisMarkLaw, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply', hJ]
    have hset : {ω : Raw | ¬ (mark ω s = 0 ∨ mark ω s = verticalMark)} =
        (fun ω => CandidateNullTransfer.markedPoint ω s) ⁻¹' ((univ : Set Plane) ×ˢ J) := by
      ext ω
      simp [CandidateNullTransfer.markedPoint, J]
    rw [hset, ← Measure.map_apply (CandidateNullTransfer.measurable_markedPoint s) (MeasurableSet.univ.prod hJ),
      CandidateNullTransfer.markedPoint_law, CandidateNullTransfer.slotLaw, Measure.prod_prod, hm, mul_zero]
  · simp only [ae_iff, not_not]
    let D : Set Marked := {p | p.1.im = 0}
    have hD : MeasurableSet D :=
      measurableSet_eq_fun (Complex.continuous_im.measurable.comp measurable_fst) measurable_const
    change rawLaw axisMarkLaw ((fun ω => CandidateNullTransfer.markedPoint ω s) ⁻¹' D) = 0
    rw [← Measure.map_apply (CandidateNullTransfer.measurable_markedPoint s) hD, CandidateNullTransfer.markedPoint_law]
    apply CandidateNullTransfer.slotLaw_null_of_fixed_angles axisMarkLaw s D hD
    intro a
    change (volume : Measure Plane) {z : Plane | z.im = 0} = 0
    have heq : {z : Plane | z.im = 0} =
        {z : Plane | z.re ∈ (univ : Set ℝ) ∧ z.im ∈ ({0} : Set ℝ)} := by ext; simp
    rw [heq, coordinate_rectangle_volume _ _ MeasurableSet.univ (measurableSet_singleton _)]
    simp

private def horizontalInterval (right : Bool) (n : ℕ) : Set ℝ :=
  if right then Ioo 0 (n : ℝ) else Ioo (-(n : ℝ)) 0

private theorem horizontalInterval_measurable (right : Bool) (n : ℕ) :
    MeasurableSet (horizontalInterval right n) := by
  cases right <;> exact measurableSet_Ioo

private theorem horizontalInterval_volume (right : Bool) (n : ℕ) :
    (volume : Measure ℝ) (horizontalInterval right n) = (n : ℝ≥0∞) := by
  cases right <;> simp [horizontalInterval, Real.volume_Ioo, ENNReal.ofReal_natCast]

private def verticalStrip (ε : ℝ) (right : Bool) (n : ℕ) : Set Marked :=
  {z : Plane | z.re ∈ horizontalInterval right n ∧ z.im ∈ Ioo (-ε/2) (ε/2)} ×ˢ
    ({verticalMark} : Set Inclination)

private theorem verticalStrip_measurable (ε : ℝ) (right : Bool) (n : ℕ) :
    MeasurableSet (verticalStrip ε right n) := by
  exact ((horizontalInterval_measurable right n).preimage Complex.continuous_re.measurable).inter
    (measurableSet_Ioo.preimage Complex.continuous_im.measurable) |>.prod (measurableSet_singleton _)

private theorem verticalStrip_intensity (ε : ℝ) (right : Bool) (n : ℕ) :
    intensity axisMarkLaw (verticalStrip ε right n) =
      ((n : ℝ≥0∞) * ENNReal.ofReal ε) * (1/2) := by
  unfold intensity verticalStrip
  rw [Measure.prod_prod, axisMarkLaw_vertical, coordinate_rectangle_volume _ _
    (horizontalInterval_measurable right n) measurableSet_Ioo, horizontalInterval_volume, Real.volume_Ioo]
  congr 3
  ring

private theorem ae_active_in_vertical_strip (ε : ℝ) (hε : 0 < ε) (right : Bool) :
    ∀ᵐ ω ∂rawLaw axisMarkLaw, ∃ (n : ℕ) (s : Slot),
      active ω s ∧ (point ω s, mark ω s) ∈ verticalStrip ε right n := by
  apply ae_occupied_of_regions_rate_tendsto axisMarkLaw
    (verticalStrip ε right) (verticalStrip_measurable ε right)
  · intro n
    rw [verticalStrip_intensity]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
      (ENNReal.div_ne_top (by norm_num) (by norm_num))
  · have hrate (n : ℕ) :
        (intensity axisMarkLaw (verticalStrip ε right n)).toReal = (ε/2) * (n : ℝ) := by
      rw [verticalStrip_intensity, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hε.le]
      norm_num [ENNReal.toReal_div]
      ring
    simp_rw [hrate]
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)

private theorem real_axis_intersects_vertical_segment (s : Segment)
    (hmark : s.inclination = verticalMark)
    (hpos : s.center.im ∈ Ioo (-s.length/2) (s.length/2)) :
    ((s.center.re : ℝ) : ℂ) ∈ s.carrier := by
  rw [s.carrier_of_angle (Real.pi / 2) hmark.symm,
    SegmentIncidence.carrierAt_parameter _ _ _ s.length_pos]
  refine ⟨-s.center.im, ⟨by linarith [hpos.2], by linarith [hpos.1]⟩, ?_⟩
  have hI : unitDirection (Real.pi / 2) = Complex.I := by
    apply Complex.ext <;> simp [unitDirection, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hI]
  apply Complex.ext <;> simp [Complex.real_smul]

private theorem horizontal_off_axis (s : Segment) (hmark : s.inclination = 0)
    (hpos : s.center.im ≠ 0) (x : ℝ) :
    (x : ℂ) ∉ s.carrier := by
  rw [s.carrier_of_angle 0 (by simpa using hmark.symm),
    SegmentIncidence.carrierAt_parameter _ _ _ s.length_pos]
  rintro ⟨t,_,ht⟩
  have hi := congrArg Complex.im ht
  simp [unitDirection, Complex.real_smul] at hi
  exact hpos hi

theorem axis_mirror_escape_probability_zero (ε : ℝ) (hε : 0 < ε) :
    rawLaw axisMarkLaw (RandomBilliard.escapeEvent ε hε (0 : Direction)) = 0 := by
  have h := (ae_active_in_vertical_strip ε hε false).and (ae_active_in_vertical_strip ε hε true)
  suffices hnone : ∀ᵐ ω ∂rawLaw axisMarkLaw,
      ω ∉ RandomBilliard.escapeEvent ε hε (0 : Direction) by
    simpa only [ae_iff, not_not, Set.setOf_mem_eq] using hnone
  filter_upwards [h, ae_axis_candidate_geometry] with ω hω hg
  obtain ⟨⟨nL,sL,hL,hsL⟩,⟨nR,sR,hR,hsR⟩⟩ := hω
  let E := RandomBilliard.environment ε hε ω
  let l := (point ω sL).re
  let r := (point ω sR).re
  have wall (right : Bool) (n : ℕ) (s : Slot) (hs : active ω s)
      (hm : (point ω s, mark ω s) ∈ verticalStrip ε right n) :
      (((point ω s).re : ℝ) : ℂ) ∈ E.mirrors := by
    apply Set.mem_iUnion.mpr
    refine ⟨⟨s,hs⟩,?_⟩
    exact real_axis_intersects_vertical_segment (PoissonModel.segment ε hε ω ⟨s,hs⟩)
      (by change mark ω s = verticalMark; exact hm.2) hm.1.2
  have hl : l < 0 := hsL.1.1.2
  have hr : 0 < r := hsR.1.1.1
  change ¬ Billiard.TrueEscape E ((0 : Plane), (0 : Direction))
  apply Billiard.axis_no_escape_between_walls E l r hl hr
    (wall false nL sL hL hsL) (wall true nR sR hR hsR)
  intro i y hi
  rcases (hg i.val).1 with hm | hm
  · exact (horizontal_off_axis (E.mirror i) hm (hg i.val).2 y hi).elim
  · exact hm

#print axioms axis_mirror_escape_probability_zero
end Q32
