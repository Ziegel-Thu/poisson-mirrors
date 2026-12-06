import FlatSupportMarginal

/-! Actual chart coordinates for the L² and AE descent steps of A2.
The source measure is the actual area comap, and the target measure is the
actual restricted Euclidean volume. The identities follow from FlatMeasures. -/

noncomputable section
open Set MeasureTheory

namespace Q32.FlatSurface

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

def parallelChartBaseMap (e : DirectionChart M) (x : e.val.source) : Plane := e.val x.val

def parallelChartProductMap (e : DirectionChart M) : e.val.source × Direction → Plane × Direction :=
  Prod.map (parallelChartBaseMap e) id

theorem parallelChartBaseMap_measurableEmbedding (e : DirectionChart M) :
    MeasurableEmbedding (parallelChartBaseMap e) := by
  exact e.val.isOpenEmbedding_restrict.measurableEmbedding

theorem parallelChartProductMap_measurableEmbedding (e : DirectionChart M) :
    MeasurableEmbedding (parallelChartProductMap e) := by
  exact (parallelChartBaseMap_measurableEmbedding e).prodMap MeasurableEmbedding.id

/-- The actual source chart area is transported to restricted Euclidean volume. -/
theorem parallelChartBaseMap_map_measure (h : OrientedFlatAtlas M)
    (μ : FlatMeasures h) (e : DirectionChart M) :
    Measure.map (parallelChartBaseMap e) (μ.area.comap (Subtype.val : e.val.source → M)) =
      (volume : Measure Plane).restrict e.val.target := by
  have hforward : AEMeasurable e.val
      (Measure.map (Subtype.val : e.val.source → M)
        (μ.area.comap (Subtype.val : e.val.source → M))) := by
    rw [map_comap_subtype_coe e.val.open_source.measurableSet]
    apply aemeasurable_restrict_of_measurable_subtype e.val.open_source.measurableSet
    exact e.val.continuousOn_toFun.restrict.measurable
  calc
    _ = Measure.map e.val (Measure.map (Subtype.val : e.val.source → M)
        (μ.area.comap (Subtype.val : e.val.source → M))) :=
      (hforward.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable).symm
    _ = _ := by
      rw [map_comap_subtype_coe e.val.open_source.measurableSet,
        flatMeasures_area_map_chart h μ e]

/-- Cartesian chart coordinates preserve the actual local product measures. -/
theorem parallelChartProductMap_measurePreserving (h : OrientedFlatAtlas M)
    (μ : FlatMeasures h) (e : DirectionChart M) :
    MeasurePreserving (parallelChartProductMap e)
      ((μ.area.comap (Subtype.val : e.val.source → M)).prod angleHaar)
      (((volume : Measure Plane).restrict e.val.target).prod angleHaar) := by
  have hbase : MeasurePreserving (parallelChartBaseMap e)
      (μ.area.comap (Subtype.val : e.val.source → M))
      ((volume : Measure Plane).restrict e.val.target) :=
    ⟨(parallelChartBaseMap_measurableEmbedding e).measurable,
      parallelChartBaseMap_map_measure h μ e⟩
  letI : SigmaFinite (μ.area.comap (Subtype.val : e.val.source → M)) :=
    SigmaFinite.of_map _ hbase.aemeasurable (by rw [hbase.map_eq]; infer_instance)
  exact hbase.prod (MeasurePreserving.id angleHaar)

/-- The chosen chart coordinate maps are the actual quotient direction maps. -/
theorem chartPull_parallelChartProductMap (h : OrientedFlatAtlas M)
    (f : DirectionBundle h → ℂ) (e : DirectionChart M) (w : e.val.source × Direction) :
    chartPull h f e (parallelChartProductMap e w) = f (directionChartMap h e w) := by
  have ht := e.val.map_source w.1.property
  simp [chartPull, parallelChartProductMap, parallelChartBaseMap, ht,
    directionChartMap, e.val.left_inv w.1.property]

/-- The actual phase chart is a measurable embedding onto its full local domain. -/
theorem parallelDirectionChartMap_measurableEmbedding (h : OrientedFlatAtlas M)
    (e : DirectionChart M) : MeasurableEmbedding (directionChartMap h e) := by
  have hdomain : IsOpen {q : DirectionBundle h | directionProj h q ∈ e.val.source} :=
    e.val.open_source.preimage (directionProj_continuous h)
  exact (MeasurableEmbedding.subtype_coe hdomain.measurableSet).comp
    (directionLocalMeasurableEquiv h e).symm.measurableEmbedding

#print axioms parallelChartBaseMap_map_measure
#print axioms parallelChartProductMap_measurePreserving
#print axioms chartPull_parallelChartProductMap
#print axioms parallelDirectionChartMap_measurableEmbedding
end Q32.FlatSurface
