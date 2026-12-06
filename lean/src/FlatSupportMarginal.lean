import FlatSurfaceDefs

/-!
# Actual flat-chart measures and the Liouville base marginal

These are consequences of `FlatMeasures.area_chart` and
`FlatMeasures.liouville_chart`.  No product trivialization of the whole direction
bundle, finite total area, or sigma-finiteness premise is added.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace Q32.FlatSurface

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The bundle projection maps each actual local angular product to the
restriction of its actual area measure. -/
theorem flatMeasures_chart_map_directionProj
    (h : OrientedFlatAtlas M) (μ : FlatMeasures h) (e : DirectionChart M) :
    Measure.map (directionProj h)
      (μ.liouville.restrict {q | directionProj h q ∈ e.val.source}) =
      μ.area.restrict e.val.source := by
  rw [μ.liouville_chart e]
  change Measure.map (directionProj h)
    (Measure.map (directionChartMap h e)
      ((μ.area.comap (Subtype.val : e.val.source → M)).prod angleHaar)) = _
  rw [Measure.map_map (directionProj_measurable h)
    (directionChartMap_continuous h e).measurable]
  have heq : directionProj h ∘ directionChartMap h e =
      (Subtype.val : e.val.source → M) ∘ Prod.fst := by
    funext x
    rfl
  rw [heq, ← Measure.map_map measurable_subtype_coe measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul,
    map_comap_subtype_coe e.val.open_source.measurableSet]

/-- Countably many actual charts assemble the actual area marginal. -/
theorem flatMeasures_map_directionProj
    (h : OrientedFlatAtlas M) (μ : FlatMeasures h) :
    Measure.map (directionProj h) μ.liouville = μ.area := by
  obtain ⟨C, hC, hcover, _⟩ := direction_countable_chart_cover h
  letI : Countable C := hC.to_subtype
  have hcover' : (⋃ e : C, e.val.val.source) = Set.univ := by
    simpa only [Set.iUnion_subtype] using hcover
  apply Measure.ext_of_iUnion_eq_univ hcover'
  intro e
  calc
    _ = Measure.map (directionProj h)
        (μ.liouville.restrict {q | directionProj h q ∈ e.val.val.source}) :=
      Measure.restrict_map (directionProj_measurable h) e.val.val.open_source.measurableSet
    _ = _ := flatMeasures_chart_map_directionProj h μ e.val

omit [SecondCountableTopology M] in
/-- The actual forward chart transports the actual area restriction to
Euclidean volume on its target.  Raw partial-chart maps are used only with
their correct restricted measures. -/
theorem flatMeasures_area_map_chart
    (h : OrientedFlatAtlas M) (μ : FlatMeasures h) (e : DirectionChart M) :
    Measure.map e.val (μ.area.restrict e.val.source) =
      (volume : Measure Plane).restrict e.val.target := by
  have hsymm : AEMeasurable e.val.symm
      ((volume : Measure Plane).restrict e.val.target) := by
    apply aemeasurable_restrict_of_measurable_subtype e.val.open_target.measurableSet
    exact (e.val.continuousOn_invFun.restrict).measurable
  have hforward : AEMeasurable e.val
      (Measure.map e.val.symm ((volume : Measure Plane).restrict e.val.target)) := by
    rw [← μ.area_chart e]
    apply aemeasurable_restrict_of_measurable_subtype e.val.open_source.measurableSet
    exact (e.val.continuousOn_toFun.restrict).measurable
  rw [μ.area_chart e, hforward.map_map_of_aemeasurable hsymm]
  have heq : e.val ∘ e.val.symm =ᵐ[(volume : Measure Plane).restrict e.val.target] id := by
    filter_upwards [ae_restrict_mem e.val.open_target.measurableSet] with z hz
    exact e.val.right_inv hz
  rw [Measure.map_congr heq, Measure.map_id]

#print axioms flatMeasures_chart_map_directionProj
#print axioms flatMeasures_map_directionProj
#print axioms flatMeasures_area_map_chart

end Q32.FlatSurface
