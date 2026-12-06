import FlatSupportMarginal
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Actual area transport on flat charts and its compatibility with local
metric isometries.  Only the finite Euclidean normalization is parameterized;
the surface consumer supplies it from Haar uniqueness. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace Q32.FlatSurface

section ChartImage
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M]

/-- Area of a measurable set inside an actual flat chart is the Euclidean
area of its actual image, using the given area-chart formula. -/
theorem flatMeasures_area_chart_image
    (h : OrientedFlatAtlas M) (μ : FlatMeasures h) (e : DirectionChart M)
    (A : Set M) (hA : MeasurableSet A) (hsub : A ⊆ e.val.source) :
    μ.area A = (volume : Measure Plane) (e.val '' A) := by
  have hsymm : AEMeasurable e.val.symm
      ((volume : Measure Plane).restrict e.val.target) := by
    apply aemeasurable_restrict_of_measurable_subtype e.val.open_target.measurableSet
    exact (e.val.continuousOn_invFun.restrict).measurable
  calc
    μ.area A = (μ.area.restrict e.val.source) A := by
      rw [Measure.restrict_apply hA, inter_eq_left.mpr hsub]
    _ = (Measure.map e.val.symm ((volume : Measure Plane).restrict e.val.target)) A := by
      rw [μ.area_chart e]
    _ = ((volume : Measure Plane).restrict e.val.target) (e.val.symm ⁻¹' A) :=
      Measure.map_apply_of_aemeasurable hsymm hA
    _ = (volume : Measure Plane) ((e.val.symm ⁻¹' A) ∩ e.val.target) :=
      Measure.restrict_apply' e.val.open_target.measurableSet
    _ = (volume : Measure Plane) (e.val '' A) := by
      congr 1
      ext z
      constructor
      · rintro ⟨hzA, hzT⟩
        exact ⟨e.val.symm z, hzA, e.val.right_inv hzT⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨by simpa only [Set.mem_preimage, e.val.left_inv (hsub hx)] using hx,
          e.val.map_source (hsub hx)⟩
end ChartImage

section MetricImage
variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]

/-- A map that is an isometry on a genuine subtype preserves Hausdorff area
of every set contained in that subtype. -/
theorem isometryOn_hausdorff_two_image
    (f : M → N) (U : Set M) (hf : Isometry (fun x : U => f x.val))
    (A : Set M) (hsub : A ⊆ U) :
    (Measure.hausdorffMeasure 2 : Measure N) (f '' A) =
      (Measure.hausdorffMeasure 2 : Measure M) A := by
  let T : Set U := (Subtype.val : U → M) ⁻¹' A
  have hval : (Subtype.val : U → M) '' T = A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hsub hx⟩, hx, rfl⟩
  have himage : (fun x : U => f x.val) '' T = f '' A := by
    rw [← hval, Set.image_image]
  calc
    (Measure.hausdorffMeasure 2 : Measure N) (f '' A) =
        (Measure.hausdorffMeasure 2 : Measure U) T := by
      rw [← himage]
      exact hf.hausdorffMeasure_image (Or.inl (by norm_num : (0 : ℝ) ≤ 2)) T
    _ = (Measure.hausdorffMeasure 2 : Measure M) A := by
      rw [← hval]
      have hi := (isometry_subtype_coe : Isometry (Subtype.val : U → M)).hausdorffMeasure_image
        (Or.inl (by norm_num : (0 : ℝ) ≤ 2)) T
      exact hi.symm
end MetricImage

section LocalArea
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M]

/-- The actual area agrees locally with the fixed Euclidean normalization
of Hausdorff area whenever the actual chart is a metric isometry there. -/
theorem flatMeasures_restrict_eq_smul_hausdorff_of_isometry
    (h : OrientedFlatAtlas M) (μ : FlatMeasures h) (e : DirectionChart M)
    (U : Set M) (hU : IsOpen U) (hsub : U ⊆ e.val.source)
    (hiso : Isometry (fun x : U => e.val x.val))
    (c : ℝ≥0)
    (hc : (volume : Measure Plane) = c • (Measure.hausdorffMeasure 2 : Measure Plane)) :
    μ.area.restrict U = (c • (Measure.hausdorffMeasure 2 : Measure M)).restrict U := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA, Measure.smul_apply]
  rw [flatMeasures_area_chart_image h μ e (A ∩ U)
    (hA.inter hU.measurableSet) (inter_subset_right.trans hsub)]
  rw [hc, Measure.smul_apply,
    isometryOn_hausdorff_two_image e.val U hiso (A ∩ U) inter_subset_right]
end LocalArea

#print axioms flatMeasures_area_chart_image
#print axioms isometryOn_hausdorff_two_image
#print axioms flatMeasures_restrict_eq_smul_hausdorff_of_isometry
end Q32.FlatSurface
