import FlatSupportConeAreaCharts
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The area part of the cone finite-mass argument: actual locally isometric
flat coordinates determine area from the ambient Hausdorff two-measure.
No compatibility with an oriented cone atlas is assumed. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace Q32.FlatSurface

local instance planeHausdorffTwo_isAddHaar :
    Measure.IsAddHaarMeasure (Measure.hausdorffMeasure 2 : Measure Plane) := by
  have hdim : (Module.finrank ℝ Plane : ℝ) = 2 := by
    simp only [Plane, Complex.finrank_real_complex, Nat.cast_two]
  rw [← hdim]
  infer_instance

/-- The fixed finite normalizing scalar between Euclidean area and the
library's diameter-normalized Hausdorff two-measure. -/
def planeAreaScale : ℝ≥0 :=
  Measure.addHaarScalarFactor (volume : Measure Plane) (Measure.hausdorffMeasure 2)

theorem plane_volume_eq_smul_hausdorff :
    (volume : Measure Plane) = planeAreaScale • Measure.hausdorffMeasure 2 := by
  exact Measure.isAddLeftInvariant_eq_smul (volume : Measure Plane)
    (Measure.hausdorffMeasure 2)

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The same finite Euclidean normalization holds globally on the actual
regular surface because its actual flat charts are locally metric isometries. -/
theorem surfaceArea_eq_smul_hausdorff
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) :
    μ.area = planeAreaScale • (Measure.hausdorffMeasure 2 :
      Measure (RegularPart X sing)) := by
  classical
  letI : ProperSpace X := surface.proper
  let chart (x : RegularPart X sing) : DirectionChart (RegularPart X sing) :=
    ⟨chartAt Plane x, chart_mem_atlas Plane x⟩
  have hlocal : ∀ x : RegularPart X sing,
      ∃ U : Set (RegularPart X sing), IsOpen U ∧ x ∈ U ∧
        U ⊆ (chart x).val.source ∧ Isometry (fun y : U => (chart x).val y.val) := by
    intro x
    exact surface.regular_local_metric (chartAt Plane x) (chart_mem_atlas Plane x)
      x (mem_chart_source Plane x)
  choose U hU hxU hsub hiso using hlocal
  obtain ⟨C, hC, hcover⟩ :=
    (isLindelof_univ : IsLindelof (Set.univ : Set (RegularPart X sing))).elim_countable_subcover
      U hU (by intro x _; exact Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  letI : Countable C := hC.to_subtype
  have hcover' : (⋃ x : C, U x.val) = Set.univ := by
    rw [Set.iUnion_subtype]
    exact Set.eq_univ_of_univ_subset hcover
  apply Measure.ext_of_iUnion_eq_univ hcover'
  intro x
  exact flatMeasures_restrict_eq_smul_hausdorff_of_isometry surface.regularFlat μ
    (chart x.val) (U x.val) (hU x.val) (hsub x.val) (hiso x.val)
    planeAreaScale plane_volume_eq_smul_hausdorff

/-- Finite ambient Hausdorff two-measure forces finite actual flat area on
the regular part.  The comparison is derived from the metric-chart interface. -/
theorem surfaceArea_lt_top_of_completed_hausdorff_lt_top
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    (A : Set X) (hA : (Measure.hausdorffMeasure 2 : Measure X) A < ⊤) :
    μ.area {y : RegularPart X sing | y.val ∈ A} < ⊤ := by
  have hH : (Measure.hausdorffMeasure 2 : Measure (RegularPart X sing))
      {y : RegularPart X sing | y.val ∈ A} ≤
      (Measure.hausdorffMeasure 2 : Measure X) A := by
    change (Measure.hausdorffMeasure 2 : Measure (RegularPart X sing))
      ((Subtype.val : RegularPart X sing → X) ⁻¹' A) ≤
      (Measure.hausdorffMeasure 2 : Measure X) A
    have hpre := (isometry_subtype_coe :
      Isometry (Subtype.val : RegularPart X sing → X)).hausdorffMeasure_preimage
      (Or.inl (by norm_num : (0 : ℝ) ≤ 2)) A
    exact hpre.le.trans (measure_mono inter_subset_left)
  rw [surfaceArea_eq_smul_hausdorff surface μ, Measure.smul_apply]
  change (planeAreaScale : ℝ≥0∞) * _ < ⊤
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hH.trans_lt hA)

#print axioms plane_volume_eq_smul_hausdorff
#print axioms surfaceArea_eq_smul_hausdorff
#print axioms surfaceArea_lt_top_of_completed_hausdorff_lt_top
end Q32.FlatSurface
