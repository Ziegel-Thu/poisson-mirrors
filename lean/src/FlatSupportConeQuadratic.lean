import FlatSupportConeArea
import FlatSupportConeMetric

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace Q32.FlatSurface

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  {p : {x : X // x ∈ sing}}

/-- A compact polar rectangle, including the entire zero-radius edge. -/
def coneScaledRectangle (N : ConeBall X sing p) (b : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc 0 b ×ˢ Set.Icc 0 (b * N.angle)

/-- The actual raw quotient point associated to a point in the polar rectangle. -/
def coneScaledPolarPoint (N : ConeBall X sing p) (b : ℝ) (hbN : b < N.radius) (u : coneScaledRectangle N b) :
    {q : ConeRaw N.angle // (coneRawRadius q : ℝ) < N.radius} :=
  ⟨coneRawMk N.angle ⟨u.val.1, u.property.1.1⟩ ((u.val.2 / b : ℝ) : AddCircle N.angle), by
    change u.val.1 < N.radius
    exact lt_of_le_of_lt u.property.1.2 hbN⟩

/-- The polar rectangle parametrizes points of the actual metric cone ball. -/
def coneScaledParameter (N : ConeBall X sing p) (b : ℝ) (hbN : b < N.radius) (u : coneScaledRectangle N b) : X :=
  (N.model.symm (coneScaledPolarPoint N b hbN u)).val

/-- Rescale the angular rectangle axis by b, making the Lipschitz bound independent of b. -/
theorem coneScaledParameter_lipschitz (N : ConeBall X sing p)
    (b : ℝ) (hb : 0 < b) (hbN : b < N.radius) :
    LipschitzWith 2 (coneScaledParameter N b hbN) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have hd := N.dist_eq (N.model.symm (coneScaledPolarPoint N b hbN u))
    (N.model.symm (coneScaledPolarPoint N b hbN v))
  simp only [Equiv.apply_symm_apply] at hd
  change dist (coneScaledParameter N b hbN u) (coneScaledParameter N b hbN v) = _ at hd
  rw [hd]
  have hu : |u.val.1 - v.val.1| ≤ dist u v := by
    change dist u.val.1 v.val.1 ≤ dist u.val v.val
    exact le_max_left _ _
  have hv : |u.val.2 - v.val.2| ≤ dist u v := by
    change dist u.val.2 v.val.2 ≤ dist u.val v.val
    exact le_max_right _ _
  have hpolar := coneMassRawDist_polar_le N.angle ⟨u.val.1, u.property.1.1⟩
    ⟨v.val.1, v.property.1.1⟩ (u.val.2 / b) (v.val.2 / b) b
    hb.le u.property.1.2 v.property.1.2
  have hcancel : b * |u.val.2 / b - v.val.2 / b| = |u.val.2 - v.val.2| := by
    rw [← sub_div, abs_div, abs_of_pos hb]
    field_simp
  rw [hcancel] at hpolar
  calc
    _ ≤ |u.val.1 - v.val.1| + |u.val.2 - v.val.2| := hpolar
    _ ≤ dist u v + dist u v := add_le_add hu hv
    _ = _ := by norm_num; ring

/-- The quotient construction covers the actual half-radius ball, including
the cone vertex; no punctured-neighborhood compactness is asserted. -/
theorem coneScaledParameter_covers (N : ConeBall X sing p)
    (b : ℝ) (hb : 0 < b) (hbN : b < N.radius) :
    Metric.closedBall p.val b ⊆ Set.range (coneScaledParameter N b hbN) := by
  letI : Fact (0 < N.angle) := ⟨N.angle_pos⟩
  intro x hx
  have hx' : x ∈ Metric.ball p.val N.radius :=
    lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hbN
  let xb : Metric.ball p.val N.radius := ⟨x, hx'⟩
  obtain ⟨⟨r, θ⟩, hq⟩ := Quotient.exists_rep (N.model xb).val
  change coneRawMk N.angle r θ = (N.model xb).val at hq
  have hr : (r : ℝ) ≤ b := by
    have hrad := coneBall_model_radius N xb
    rw [← hq, coneMassRawRadius_mk] at hrad
    exact hrad.trans_le (Metric.mem_closedBall.mp hx)
  let t := AddCircle.equivIco N.angle 0 θ
  let u : coneScaledRectangle N b := ⟨((r : ℝ), b * t.val),
    ⟨⟨r.property, hr⟩, ⟨mul_nonneg hb.le t.property.1,
      mul_le_mul_of_nonneg_left (by simpa using t.property.2.le) hb.le⟩⟩⟩
  refine ⟨u, ?_⟩
  have hraw : coneScaledPolarPoint N b hbN u = N.model xb := by
    apply Subtype.ext
    change coneRawMk N.angle r ((b * t.val / b : ℝ) : AddCircle N.angle) = (N.model xb).val
    have hcancel : b * t.val / b = t.val := by field_simp
    rw [hcancel]
    have ht : (t.val : AddCircle N.angle) = θ := by
      exact AddCircle.coe_equivIco
    rw [ht]
    exact hq
  change (N.model.symm (coneScaledPolarPoint N b hbN u)).val = x
  rw [hraw, N.model.symm_apply_apply]

variable [MeasurableSpace X] [BorelSpace X]
/-- Explicit quadratic Hausdorff mass on the actual completed metric cone. -/
theorem cone_closedBall_hausdorff_quadratic (N : ConeBall X sing p)
    (b : ℝ) (hb : 0 < b) (hbN : b < N.radius) :
    (Measure.hausdorffMeasure 2 : Measure X) (Metric.closedBall p.val b) ≤
      ENNReal.ofReal (4 * N.angle * b ^ 2) := by
  have himage := (coneScaledParameter_lipschitz N b hb hbN).hausdorffMeasure_image_le
    (by norm_num : (0 : ℝ) ≤ 2) Set.univ
  have hrect := (isometry_subtype_coe :
      Isometry (Subtype.val : coneScaledRectangle N b → ℝ × ℝ)).hausdorffMeasure_image
    (Or.inl (by norm_num : (0 : ℝ) ≤ 2)) Set.univ
  rw [Set.image_univ, Subtype.range_coe] at hrect
  have hm : (Measure.hausdorffMeasure 2 : Measure (coneScaledRectangle N b)) Set.univ =
      ENNReal.ofReal b * ENNReal.ofReal (b * N.angle) := by
    rw [← hrect, hausdorffMeasure_prod_real]
    simp only [coneScaledRectangle, MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
  calc
    _ ≤ (Measure.hausdorffMeasure 2 : Measure X) (Set.range (coneScaledParameter N b hbN)) :=
      measure_mono (coneScaledParameter_covers N b hb hbN)
    _ ≤ (2 : ℝ≥0∞) ^ (2 : ℝ) *
        (Measure.hausdorffMeasure 2 : Measure (coneScaledRectangle N b)) Set.univ := by
      simpa only [Set.image_univ, ENNReal.coe_ofNat] using himage
    _ = _ := by
      rw [hm, ENNReal.rpow_ofNat]
      norm_num
      rw [← ENNReal.ofReal_mul hb.le]
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

#print axioms cone_closedBall_hausdorff_quadratic
end Q32.FlatSurface
