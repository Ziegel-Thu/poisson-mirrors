import Q32ShortChartBySmoothing
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_chartPathBuffer (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) :
    Q32ChartPathBufferLeaf surface μ F := by
  intro e t z hz he
  let p (r : ℝ) := directionProj surface.regularFlat (F.map r z)
  let K := p '' Icc 0 t
  have hK : IsCompact K := isCompact_Icc.image (q32_good_flow_base_continuous surface μ F z hz)
  have hKsub : K ⊆ e.val.source := by rintro _ ⟨r,hr,rfl⟩; exact he r hr
  obtain ⟨ε,hε,hεsub⟩ := hK.exists_thickening_subset_open e.val.open_source hKsub
  let J := e.val '' K
  have hJ : IsCompact J := hK.image_of_continuousOn (e.val.continuousOn.mono hKsub)
  have hJsub : J ⊆ e.val.target := by
    rintro _ ⟨q,hq,rfl⟩
    exact e.val.map_source (hKsub hq)
  obtain ⟨η,hη,hηsub⟩ := hJ.exists_cthickening_subset_open e.val.open_target hJsub
  refine ⟨min ε η, lt_min hε hη, ?_⟩
  intro r hr
  have hpm : p r ∈ K := ⟨r,hr,rfl⟩
  have hem : e.val (p r) ∈ J := ⟨p r,hpm,rfl⟩
  refine ⟨hKsub hpm,?_,?_⟩
  · intro q hq
    have hmem : q ∈ Metric.ball (p r) (min ε η) := hq
    exact hεsub (Metric.ball_subset_thickening hpm _ (Metric.ball_subset_ball (min_le_left _ _) hmem))
  · exact (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans
      ((Metric.closedBall_subset_cthickening hem _).trans hηsub)

#print axioms q32_chartPathBuffer
#print axioms q32_good_flow_base_continuous
end Q32.FlatSurface.FourierParallel
