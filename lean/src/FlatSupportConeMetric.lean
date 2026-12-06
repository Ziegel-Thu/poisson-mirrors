import FlatSupportConeBounds
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The metric part of the cone finite-mass argument.  A compact polar
rectangle parametrizes the actual half-radius ball using `ConeBall.model`;
the given exact cone distance gives a Lipschitz bound. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace Q32.FlatSurface

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  {p : {x : X // x ∈ sing}}

@[simp] theorem coneMassRawRadius_mk {a : ℝ} (r : ℝ≥0) (θ : AddCircle a) :
    coneRawRadius (coneRawMk a r θ) = r := rfl

@[simp] theorem coneMassRawDist_mk {a : ℝ} (r s : ℝ≥0) (θ φ : AddCircle a) :
    coneRawDist (coneRawMk a r θ) (coneRawMk a s φ) =
      Real.sqrt ((r : ℝ) ^ 2 + (s : ℝ) ^ 2 -
        2 * (r : ℝ) * (s : ℝ) * Real.cos (min Real.pi (dist θ φ))) := rfl

/-- The radial coordinate is the actual distance to the collapsed vertex. -/
theorem coneMassRawDist_vertex {a : ℝ} (q : ConeRaw a) :
    coneRawDist q (coneRawVertex a) = (coneRawRadius q : ℝ) := by
  refine Quotient.inductionOn q ?_
  rintro ⟨r, θ⟩
  change coneRawDist (coneRawMk a r θ) (coneRawMk a 0 0) = (r : ℝ)
  simp [Real.sqrt_sq (NNReal.coe_nonneg r)]

/-- The prescribed cone model identifies radii with actual ambient distances. -/
theorem coneBall_model_radius (N : ConeBall X sing p) (x : Metric.ball p.val N.radius) :
    (coneRawRadius (N.model x).val : ℝ) = dist (x : X) p.val := by
  have h := N.dist_eq x ⟨p.val, Metric.mem_ball_self N.radius_pos⟩
  rw [N.center, coneMassRawDist_vertex] at h
  exact h.symm

/-- A compact polar rectangle, including the entire zero-radius edge. -/
def coneHalfRectangle (N : ConeBall X sing p) : Set (ℝ × ℝ) :=
  Set.Icc 0 (N.radius / 2) ×ˢ Set.Icc 0 N.angle

/-- The actual raw quotient point associated to a point in the polar rectangle. -/
def coneHalfPolarPoint (N : ConeBall X sing p) (u : coneHalfRectangle N) :
    {q : ConeRaw N.angle // (coneRawRadius q : ℝ) < N.radius} :=
  ⟨coneRawMk N.angle ⟨u.val.1, u.property.1.1⟩ (u.val.2 : AddCircle N.angle), by
    change u.val.1 < N.radius
    exact lt_of_le_of_lt u.property.1.2 (half_lt_self N.radius_pos)⟩

/-- The polar rectangle parametrizes points of the actual metric cone ball. -/
def coneHalfParameter (N : ConeBall X sing p) (u : coneHalfRectangle N) : X :=
  (N.model.symm (coneHalfPolarPoint N u)).val

/-- The Lipschitz constant comes directly from the bounded radial coordinate. -/
def coneHalfLipschitzConstant (N : ConeBall X sing p) : ℝ≥0 :=
  1 + ⟨N.radius / 2, (half_pos N.radius_pos).le⟩

/-- The genuine cone distance makes the polar parameter map Lipschitz. -/
theorem coneHalfParameter_lipschitz (N : ConeBall X sing p) :
    LipschitzWith (coneHalfLipschitzConstant N) (coneHalfParameter N) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have hd := N.dist_eq (N.model.symm (coneHalfPolarPoint N u))
    (N.model.symm (coneHalfPolarPoint N v))
  simp only [Equiv.apply_symm_apply] at hd
  change dist (coneHalfParameter N u) (coneHalfParameter N v) = _ at hd
  rw [hd]
  have hu : |u.val.1 - v.val.1| ≤ dist u v := by
    change dist u.val.1 v.val.1 ≤ dist u.val v.val
    exact le_max_left _ _
  have hv : |u.val.2 - v.val.2| ≤ dist u v := by
    change dist u.val.2 v.val.2 ≤ dist u.val v.val
    exact le_max_right _ _
  calc
    coneRawDist (coneHalfPolarPoint N u).val (coneHalfPolarPoint N v).val ≤
        |u.val.1 - v.val.1| + N.radius / 2 * |u.val.2 - v.val.2| :=
      coneMassRawDist_polar_le N.angle ⟨u.val.1, u.property.1.1⟩
        ⟨v.val.1, v.property.1.1⟩ u.val.2 v.val.2 (N.radius / 2)
        (half_pos N.radius_pos).le u.property.1.2 v.property.1.2
    _ ≤ dist u v + N.radius / 2 * dist u v :=
      add_le_add hu (mul_le_mul_of_nonneg_left hv (half_pos N.radius_pos).le)
    _ = (coneHalfLipschitzConstant N : ℝ) * dist u v := by
      change _ = (1 + N.radius / 2) * dist u v
      ring

/-- The quotient construction covers the actual half-radius ball, including
the cone vertex; no punctured-neighborhood compactness is asserted. -/
theorem coneHalfParameter_covers (N : ConeBall X sing p) :
    Metric.ball p.val (N.radius / 2) ⊆ Set.range (coneHalfParameter N) := by
  letI : Fact (0 < N.angle) := ⟨N.angle_pos⟩
  intro x hx
  have hx' : x ∈ Metric.ball p.val N.radius :=
    lt_trans hx (half_lt_self N.radius_pos)
  let xb : Metric.ball p.val N.radius := ⟨x, hx'⟩
  obtain ⟨⟨r, θ⟩, hq⟩ := Quotient.exists_rep (N.model xb).val
  change coneRawMk N.angle r θ = (N.model xb).val at hq
  have hr : (r : ℝ) < N.radius / 2 := by
    have hrad := coneBall_model_radius N xb
    rw [← hq, coneMassRawRadius_mk] at hrad
    exact hrad.trans_lt hx
  let t := AddCircle.equivIco N.angle 0 θ
  let u : coneHalfRectangle N := ⟨((r : ℝ), t.val),
    ⟨⟨r.property, hr.le⟩, ⟨t.property.1, by simpa using t.property.2.le⟩⟩⟩
  refine ⟨u, ?_⟩
  have hraw : coneHalfPolarPoint N u = N.model xb := by
    apply Subtype.ext
    change coneRawMk N.angle r (t.val : AddCircle N.angle) = (N.model xb).val
    have ht : (t.val : AddCircle N.angle) = θ := by
      exact AddCircle.coe_equivIco
    rw [ht]
    exact hq
  change (N.model.symm (coneHalfPolarPoint N u)).val = x
  rw [hraw, N.model.symm_apply_apply]

/-- The compact parameter rectangle has finite Hausdorff two-measure. -/
theorem coneHalfRectangle_hausdorff_lt_top (N : ConeBall X sing p) :
    (Measure.hausdorffMeasure 2 : Measure (coneHalfRectangle N)) Set.univ < ⊤ := by
  have himage := (isometry_subtype_coe :
    Isometry (Subtype.val : coneHalfRectangle N → ℝ × ℝ)).hausdorffMeasure_image
    (Or.inl (by norm_num : (0 : ℝ) ≤ 2)) Set.univ
  have hval : (Subtype.val : coneHalfRectangle N → ℝ × ℝ) '' Set.univ =
      coneHalfRectangle N := by simp
  rw [hval] at himage
  rw [← himage, hausdorffMeasure_prod_real]
  exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top

variable [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The actual metric cone half-ball has finite ambient Hausdorff two-measure.
No surface area or flow is involved in this metric assertion. -/
theorem cone_halfBall_hausdorff_lt_top
    (surface : EuclideanConeSurface X sing) (p : {x : X // x ∈ sing}) :
    (Measure.hausdorffMeasure 2 : Measure X)
      (Metric.ball p.val ((surface.cone p).radius / 2)) < ⊤ := by
  let N := surface.cone p
  have himage := (coneHalfParameter_lipschitz N).hausdorffMeasure_image_le
    (by norm_num : (0 : ℝ) ≤ 2) Set.univ
  have hconstant : (coneHalfLipschitzConstant N : ℝ≥0∞) ^ (2 : ℝ) < ⊤ := by
    simp
  have hfinite : (Measure.hausdorffMeasure 2 : Measure X)
      (Set.range (coneHalfParameter N)) < ⊤ := by
    rw [← Set.image_univ]
    exact lt_of_le_of_lt himage (ENNReal.mul_lt_top hconstant
      (coneHalfRectangle_hausdorff_lt_top N))
  exact lt_of_le_of_lt (measure_mono (coneHalfParameter_covers N)) hfinite

#print axioms coneHalfParameter_lipschitz
#print axioms coneHalfParameter_covers
#print axioms coneHalfRectangle_hausdorff_lt_top
#print axioms cone_halfBall_hausdorff_lt_top
end Q32.FlatSurface
