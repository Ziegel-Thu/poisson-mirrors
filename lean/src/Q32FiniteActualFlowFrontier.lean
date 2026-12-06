import Q32ActualFlowLiouville
import Q32FiniteDoubleFrontier

noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace Q32.Geometry
open FlatSurface FourierParallel

/-- The remaining dynamical identification is purely geometric: for an
actual regular full-lifetime path fold the actual straight pieces through
the appropriate seam. There is no longer a flow or measure existence premise. -/
def Q32FiniteDoubleFoldedPath {E : MirrorEnvironment} (D : Q32FinitePhysicalDouble E) : Prop :=
  letI := D.metric
  letI := D.charts
  letI : MeasurableSpace D.X := borel D.X
  letI : BorelSpace D.X := ⟨rfl⟩
  ∀ z : Phase, InUnboundedComponent E z.1 →
    (∀ t, D.lift z ∈ q32ActualPartialDomain D.surface t) →
      Billiard.GlobalTrace E z (fun t : ℝ≥0 =>
        D.fold (phaseProj D.surface (q32ActualPartialMap D.surface t (D.lift z))))

theorem q32_finiteDoubleFlow_is_actual (E : MirrorEnvironment) :
    Q32FiniteDoubleFlowLeaf E (fun D => Q32FiniteDoubleFoldedPath D) := by
  intro D hfold
  letI := D.metric
  letI := D.charts
  letI : MeasurableSpace D.X := borel D.X
  letI : BorelSpace D.X := ⟨rfl⟩
  intro μ
  let hm := q32_actual_restrictedLiouville D.surface μ
  let F := q32_actualPartialConeFlow D.surface μ hm
  have hmesh := q32_partialTerminationMesh_of_endpoint D.surface μ F
    (q32_partialConeEndpoint_of_continuation D.surface μ F
      (q32_actualPartialContinuation D.surface μ hm))
  obtain ⟨A,hgood,hmap⟩ := q32_regularGeodesicFlow_of_partial_spec D.surface μ F hmesh
  refine ⟨A,?_⟩
  intro z hz hg
  have hfull : ∀ t, D.lift z ∈ q32ActualPartialDomain D.surface t := (hgood _).mp hg
  have heq : (fun t : ℝ≥0 => D.fold (phaseProj D.surface (A.map t (D.lift z)))) =
      (fun t : ℝ≥0 => D.fold (phaseProj D.surface (q32ActualPartialMap D.surface t (D.lift z)))) := by
    funext t
    rw [hmap t _ hg]
    rfl
  rw [heq]
  exact hfold z hz hfull

theorem q32_finite_unfolding_of_actual_geometry (E : MirrorEnvironment) [Finite E.Index]
    (hGP : GeneralPosition E)
    (actual_geometry : ∃ D : Q32FinitePhysicalDouble E, Q32FiniteDoubleFoldedPath D) :
    ∃ X : Type, ∃ mX : MetricSpace X,
      letI := mX
      ∃ sing : Finset X,
        ∃ cX : ChartedSpace Plane (RegularPart X sing),
          letI := cX
          letI : MeasurableSpace X := borel X
          letI : BorelSpace X := ⟨rfl⟩
          ∃ surface : EuclideanConeSurface X sing,
            ∃ μ : FlatMeasures surface.regularFlat,
              ∃ F : RegularGeodesicFlow surface μ,
                Nonempty (FiniteMirrorUnfolding E surface μ F) :=
  q32_finite_mirror_unfolding_of_geometry_and_flow E hGP Q32FiniteDoubleFoldedPath
    actual_geometry (q32_finiteDoubleFlow_is_actual E)

#print axioms q32_finiteDoubleFlow_is_actual
#print axioms q32_finite_unfolding_of_actual_geometry
end Q32.Geometry
