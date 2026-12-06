import FlatSupportMarginal
import FlatSupportConeArea
import FlatSupportConeMetric

/-!
# Geometric children of compact-base Liouville mass

The area and Liouville measures are those in `FlatMeasures`, fixed by their
genuine flat-chart formulas.  Compact sets lie in the completed surface and may
meet cone points.  No finite-area premise is added to the surface interface.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace Q32.FlatSurface

section CompletedSurface
variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The ordinary flat-chart case of local finite area. -/
theorem surfaceArea_regular_finite_open_neighborhood
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (x : X) (hx : x ∉ sing) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      μ.area {y : RegularPart X sing | y.val ∈ U} < ⊤ := by
  letI : ProperSpace X := surface.proper
  let y : RegularPart X sing := ⟨x, hx⟩
  let e : DirectionChart (RegularPart X sing) :=
    ⟨chartAt Plane y, chart_mem_atlas Plane y⟩
  let V : Set (RegularPart X sing) :=
    e.val.source ∩ e.val ⁻¹' Metric.ball (e.val y) 1
  have hV : IsOpen V := e.val.isOpen_inter_preimage Metric.isOpen_ball
  have hyV : y ∈ V := ⟨mem_chart_source Plane y, Metric.mem_ball_self zero_lt_one⟩
  have hfin : μ.area V < ⊤ := by
    have hmeas : AEMeasurable e.val (μ.area.restrict e.val.source) := by
      apply aemeasurable_restrict_of_measurable_subtype e.val.open_source.measurableSet
      exact (e.val.continuousOn_toFun.restrict).measurable
    calc
      μ.area V = (μ.area.restrict e.val.source)
          (e.val ⁻¹' Metric.ball (e.val y) 1) := by
            rw [Measure.restrict_apply' e.val.open_source.measurableSet, inter_comm]
      _ = (Measure.map e.val (μ.area.restrict e.val.source))
          (Metric.ball (e.val y) 1) :=
            (Measure.map_apply_of_aemeasurable hmeas Metric.isOpen_ball.measurableSet).symm
      _ = ((volume : Measure Plane).restrict e.val.target)
          (Metric.ball (e.val y) 1) := by
            rw [flatMeasures_area_map_chart surface.regularFlat μ e]
      _ ≤ (volume : Measure Plane) (Metric.ball (e.val y) 1) := Measure.restrict_le_self _
      _ < ⊤ := measure_ball_lt_top
  have hopen : IsOpen {z : X | z ∉ sing} := sing.finite_toSet.isClosed.isOpen_compl
  refine ⟨Subtype.val '' V, hopen.isOpenMap_subtype_val V hV, ⟨y, hyV, rfl⟩, ?_⟩
  have heq : {z : RegularPart X sing | z.val ∈ Subtype.val '' V} = V := by
    ext z
    constructor
    · rintro ⟨w, hw, hwz⟩
      have : w = z := Subtype.ext hwz
      simpa only [this] using hw
    · intro hz
      exact ⟨z, hz, rfl⟩
  rw [heq]
  exact hfin

/-- The regular part of the actual metric cone half-ball has finite genuine
area.  The proof combines the metric polar-rectangle bound with the actual
flat-chart identification of area and Hausdorff two-measure. -/
theorem surfaceArea_cone_halfBall_lt_top
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (p : {x : X // x ∈ sing}) :
    μ.area {y : RegularPart X sing |
      dist y.val p.val < (surface.cone p).radius / 2} < ⊤ := by
  exact surfaceArea_lt_top_of_completed_hausdorff_lt_top surface μ
    (Metric.ball p.val ((surface.cone p).radius / 2))
    (cone_halfBall_hausdorff_lt_top surface p)

/-- Local finite area at every point of the COMPLETED surface, including the
cone vertices.  The two genuine local models are explicitly separated. -/
theorem surfaceArea_finite_open_neighborhood
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      μ.area {y : RegularPart X sing | y.val ∈ U} < ⊤ := by
  classical
  by_cases hx : x ∈ sing
  · let p : {x : X // x ∈ sing} := ⟨x, hx⟩
    refine ⟨Metric.ball x ((surface.cone p).radius / 2), Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos (surface.cone p).radius_pos), ?_⟩
    exact surfaceArea_cone_halfBall_lt_top surface μ p
  · exact surfaceArea_regular_finite_open_neighborhood surface μ x hx

/-- The actual finite-neighborhood child gives finite area on every completed
compact set by a finite subcover.  It does not delete the singular points from K. -/
theorem surfaceArea_compact_lt_top
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    (K : Set X) (hK : IsCompact K) :
    μ.area {y : RegularPart X sing | y.val ∈ K} < ⊤ := by
  classical
  choose U hUopen hxU hUfinite using surfaceArea_finite_open_neighborhood surface μ
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hUopen (by
    intro x hx
    exact mem_iUnion.mpr ⟨x, hxU x⟩)
  have hsub : {x : RegularPart X sing | x.val ∈ K} ⊆
      ⋃ i ∈ F, {x : RegularPart X sing | x.val ∈ U i} := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hF hx)
    exact mem_iUnion₂.mpr ⟨i, hi, hxi⟩
  exact (measure_mono hsub).trans_lt
    ((measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.mpr (fun i hi => hUfinite i)))

/-- The completed-base mass is the mass of its regular part for the actual
area measure, obtained by composing the genuine bundle projection. -/
theorem surfaceLiouville_base_mass
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    (A : Set X) (hA : MeasurableSet A) :
    μ.liouville ((phaseProj surface) ⁻¹' A) =
      μ.area {x : RegularPart X sing | x.val ∈ A} := by
  letI : ProperSpace X := surface.proper
  have hproj : Measurable (phaseProj surface) :=
    measurable_subtype_coe.comp (directionProj_measurable surface.regularFlat)
  have hmap : Measure.map (phaseProj surface) μ.liouville =
      Measure.map (Subtype.val : RegularPart X sing → X) μ.area := by
    change Measure.map
      ((Subtype.val : RegularPart X sing → X) ∘ directionProj surface.regularFlat)
      μ.liouville = _
    rw [← Measure.map_map measurable_subtype_coe
      (directionProj_measurable surface.regularFlat),
      flatMeasures_map_directionProj surface.regularFlat μ]
  rw [← Measure.map_apply hproj hA, hmap,
    Measure.map_apply measurable_subtype_coe hA]
  rfl

end CompletedSurface

#print axioms flatMeasures_map_directionProj
#print axioms surfaceArea_regular_finite_open_neighborhood
#print axioms surfaceArea_cone_halfBall_lt_top
#print axioms surfaceArea_finite_open_neighborhood
#print axioms surfaceArea_compact_lt_top
#print axioms surfaceLiouville_base_mass

end Q32.FlatSurface
