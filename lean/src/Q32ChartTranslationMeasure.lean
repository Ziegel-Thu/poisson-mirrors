import Q32ActualJointFlow
import Q32AuxDiskPhaseMeasure

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Q32.FlatSurface

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

theorem q32_straightStep_measurePreserving (t : ℝ) :
    MeasurePreserving (straightStep t)
      ((volume : Measure Plane).prod angleHaar) ((volume : Measure Plane).prod angleHaar) := by
  let g (θ : Direction) (x : Plane) := x + t • directionVector θ
  have hcont : Continuous (fun p : Direction × Plane => p.2 + t • directionVector p.1) :=
    continuous_snd.add ((continuous_const (y := t)).smul (q32_directionVector_continuous.comp continuous_fst))
  have hg : Measurable (Function.uncurry g) := hcont.measurable
  have hpres : MeasurePreserving (fun p : Direction × Plane => (p.1,g p.1 p.2))
      (angleHaar.prod (volume : Measure Plane)) (angleHaar.prod (volume : Measure Plane)) :=
    (MeasurePreserving.id angleHaar).skew_product hg
      (Filter.Eventually.of_forall fun θ => map_add_right_eq_self volume (t • directionVector θ))
  exact (Measure.measurePreserving_swap (μ := angleHaar) (ν := (volume : Measure Plane))).comp
    (hpres.comp (Measure.measurePreserving_swap (μ := (volume : Measure Plane)) (ν := angleHaar)))

def q32_straightStepMeasurableEquiv (t : ℝ) : (Plane × Direction) ≃ᵐ (Plane × Direction) where
  toFun := straightStep t
  invFun := straightStep (-t)
  left_inv z := by rw [← straightStep_add,neg_add_cancel,straightStep_zero]
  right_inv z := by rw [← straightStep_add,add_neg_cancel,straightStep_zero]
  measurable_toFun := (q32_straightStep_measurePreserving t).measurable
  measurable_invFun := (q32_straightStep_measurePreserving (-t)).measurable

theorem q32_straightStep_measure_image (t : ℝ) (A : Set (Plane × Direction)) :
    ((volume : Measure Plane).prod angleHaar) (straightStep t '' A) =
      ((volume : Measure Plane).prod angleHaar) A := by
  let f := q32_straightStepMeasurableEquiv t
  change ((volume : Measure Plane).prod angleHaar) (f '' A) = _
  rw [← (q32_straightStep_measurePreserving t).measure_preimage_emb f.measurableEmbedding]
  change ((volume : Measure Plane).prod angleHaar) (f ⁻¹' f '' A) = _
  rw [f.injective.preimage_image]

open FourierParallel
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

def q32_chartCoordImage (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (A : Set (DirectionBundle h)) : Set (Plane × Direction) :=
  oldPhaseCoord h e '' ((Subtype.val : phaseOldDom h e → DirectionBundle h) ⁻¹' A)

theorem q32_chartCoordImage_measure (h : OrientedFlatAtlas M) (μ : FlatMeasures h)
    (e : DirectionChart M) {A : Set (DirectionBundle h)} (hA : A ⊆ phaseOldDom h e) :
    ((volume : Measure Plane).prod angleHaar) (q32_chartCoordImage h e A) =
      μ.liouville A := by
  let D := phaseOldDom h e
  let c := oldPhaseCoord h e
  let U := (Subtype.val : D → DirectionBundle h) ⁻¹' A
  let B := q32_chartCoordImage h e A
  have hsub : B ⊆ e.val.target ×ˢ (univ : Set Direction) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨e.val.map_source (directionLocalEquiv h e x).1.property, trivial⟩
  have hpres := oldPhaseCoord_measurePreserving h μ e
  have he : MeasurableEmbedding c :=
    (e.val.isOpenEmbedding_restrict.measurableEmbedding.prodMap
      MeasurableEmbedding.id).comp (directionLocalMeasurableEquiv h e).measurableEmbedding
  change ((volume : Measure Plane).prod angleHaar) B = μ.liouville A
  calc
    _ = ((volume : Measure Plane).restrict e.val.target).prod angleHaar B := by
      rw [Measure.restrict_prod_eq_prod_univ,Measure.restrict_apply' (e.val.open_target.measurableSet.prod MeasurableSet.univ),
        inter_eq_left.mpr hsub]
    _ = (μ.liouville.comap (Subtype.val : D → DirectionBundle h)) U := by
      change _ = (μ.liouville.comap (Subtype.val : D → DirectionBundle h)) U
      rw [← hpres.map_eq,he.map_apply]
      change (μ.liouville.comap (Subtype.val : D → DirectionBundle h)) (c ⁻¹' c '' U) = _
      rw [he.injective.preimage_image]
    _ = μ.liouville A := by
      have hD : MeasurableSet D := (isOpen_directionProj_source h e).measurableSet
      rw [comap_subtype_coe_apply hD]
      change μ.liouville ((Subtype.val : D → DirectionBundle h) '' (Subtype.val ⁻¹' A)) = μ.liouville A
      rw [Subtype.image_preimage_coe,inter_eq_right.mpr hA]

#print axioms q32_straightStep_measurePreserving
#print axioms q32_straightStep_measure_image
#print axioms q32_chartCoordImage_measure
end Q32.FlatSurface
