import Q32FiniteUnfoldingComposition
import Q32CanonicalLiouville
import Q32AuxDiskMeasureChange

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Q32.Geometry
open FlatSurface FourierParallel

private theorem q32_chart_target_null_of_liouville_null
    {X : Type*} [MetricSpace X] {sing : Finset X}
    [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (e : DirectionChart (RegularPart X sing)) (A : Set (RegularPhase surface))
    (hA : MeasurableSet A) (hnull : μ.liouville A = 0) :
    ∃ N : Set (Plane × Direction), MeasurableSet N ∧ physicalPhaseMeasure N = 0 ∧
      ∀ (z : Plane) (hz : z ∈ e.val.target) (θ : Direction),
        directionMk surface.regularFlat e (e.val.symm z) (e.val.map_target hz) θ ∈ A →
        (z,θ) ∈ N := by
  letI : ProperSpace X := surface.proper
  let F := directionChartMap surface.regularFlat e
  let G := parallelChartProductMap e
  let N := G '' (F ⁻¹' A)
  have hF : Measurable F := (directionChartMap_continuous surface.regularFlat e).measurable
  have hN : MeasurableSet N := (parallelChartProductMap_measurableEmbedding e).measurableSet_image.mpr (hF hA)
  refine ⟨N,hN,?_,?_⟩
  · have hvol : physicalPhaseMeasure.restrict (e.val.target ×ˢ (univ : Set Direction)) =
        ((volume : Measure Plane).restrict e.val.target).prod FlatSurface.angleHaar :=
      (Measure.restrict_prod_eq_prod_univ e.val.target).symm
    have hsub : N ⊆ e.val.target ×ˢ (univ : Set Direction) := by
      rintro _ ⟨w,hw,rfl⟩
      exact ⟨e.val.map_source w.1.property,trivial⟩
    have heq : (((volume : Measure Plane).restrict e.val.target).prod FlatSurface.angleHaar) N = physicalPhaseMeasure N := by
      rw [← hvol,Measure.restrict_apply hN,inter_eq_left.mpr hsub]
    have hc : μ.liouville.restrict {q | directionProj surface.regularFlat q ∈ e.val.source} =
        Measure.map F ((μ.area.comap (Subtype.val : e.val.source → RegularPart X sing)).prod FlatSurface.angleHaar) :=
      μ.liouville_chart e
    rw [← heq,← (parallelChartProductMap_measurePreserving surface.regularFlat μ e).map_eq,
      Measure.map_apply (parallelChartProductMap_measurableEmbedding e).measurable hN,
      show G ⁻¹' N = F ⁻¹' A from (parallelChartProductMap_measurableEmbedding e).injective.preimage_image _,
      ← Measure.map_apply hF hA,← hc,Measure.restrict_apply hA]
    exact measure_mono_null inter_subset_left hnull
  · intro z hz θ hθ
    refine ⟨(⟨e.val.symm z,e.val.map_target hz⟩,θ),hθ,?_⟩
    exact Prod.ext (e.val.right_inv hz) rfl

theorem q32_finitePhysicalLift_quasiMeasurePreserving (E : MirrorEnvironment)
    (D : Q32FinitePhysicalDouble E) :
    letI := D.metric
    letI := D.charts
    letI : MeasurableSpace D.X := borel D.X
    letI : BorelSpace D.X := ⟨rfl⟩
    ∀ μ : FlatMeasures D.surface.regularFlat,
      Measure.QuasiMeasurePreserving D.lift (physicalPhaseMeasure.restrict (unboundedPhase E)) μ.liouville := by
  letI := D.metric
  letI := D.charts
  letI : MeasurableSpace D.X := borel D.X
  letI : BorelSpace D.X := ⟨rfl⟩
  letI : ProperSpace D.X := D.surface.proper
  intro μ
  refine ⟨D.lift_measurable, Measure.AbsolutelyContinuous.mk ?_⟩
  intro A hA hμ
  rw [Measure.map_apply D.lift_measurable hA,
    Measure.restrict_apply (D.lift_measurable hA)]
  let S := {x : Plane | InUnboundedComponent E x}
  have hloc : ∀ p : S, ∃ V : Set Plane, IsOpen V ∧ p.val ∈ V ∧
      V ⊆ S ∧ physicalPhaseMeasure (D.lift ⁻¹' A ∩ (V ×ˢ (univ : Set Direction))) = 0 := by
    intro p
    obtain ⟨V,hV,hp,hVs,e,R,hchart⟩ := D.lift_local_charts p.val p.property
    obtain ⟨N,hN,hN0,hNmap⟩ := q32_chart_target_null_of_liouville_null D.surface μ e A hA hμ
    let T : Phase → Phase := fun z => (R.apply z.1,z.2+R.angle)
    have hT : MeasurePreserving T physicalPhaseMeasure physicalPhaseMeasure :=
      auxRigid_product_measurePreserving R
    refine ⟨V,hV,hp,hVs,measure_mono_null (t := T ⁻¹' N) ?_ ?_⟩
    · intro z hz
      obtain ⟨hc,hθ⟩ := hchart z.1 hz.2.1
      exact hNmap _ hc _ (by rw [← hθ]; exact hz.1)
    · rw [hT.measure_preimage hN.nullMeasurableSet,hN0]
  choose V hV hp hVs hVzero using hloc
  have hSub : S ⊆ ⋃ p : S, V p := fun p hp' => mem_iUnion.mpr ⟨⟨p,hp'⟩,hp ⟨p,hp'⟩⟩
  obtain ⟨I,hI,hIC⟩ := (IsLindelof.of_coe : IsLindelof S).elim_countable_subcover V hV hSub
  letI : Countable I := hI.to_subtype
  have hcover : (D.lift ⁻¹' A) ∩ unboundedPhase E ⊆
      ⋃ p : I, D.lift ⁻¹' A ∩ (V p.val ×ˢ (univ : Set Direction)) := by
    intro z hz
    have ho : z.1 ∈ ⋃ p ∈ I, V p := hIC hz.2
    simp only [mem_iUnion] at ho
    obtain ⟨p,hp,hv⟩ := ho
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hz.1,hv,trivial⟩
  exact measure_mono_null hcover (measure_iUnion_null fun p => hVzero p.val)

theorem q32_finiteDoubleMeasure (E : MirrorEnvironment) : Q32FiniteDoubleMeasureLeaf E := by
  intro D
  letI := D.metric
  letI := D.charts
  letI : MeasurableSpace D.X := borel D.X
  letI : BorelSpace D.X := ⟨rfl⟩
  obtain ⟨μ⟩ := q32_construct_flatMeasures D.surface
  exact ⟨μ,q32_finitePhysicalLift_quasiMeasurePreserving E D μ⟩

#print axioms q32_finitePhysicalLift_quasiMeasurePreserving
#print axioms q32_finiteDoubleMeasure
end Q32.Geometry
