import Q32PhysicalLiftMeasure

noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace Q32.Geometry
open FlatSurface FourierParallel

theorem q32_finite_mirror_unfolding_of_geometry_and_flow (E : MirrorEnvironment) [Finite E.Index]
    (hGP : GeneralPosition E)
    (SeamCompatible : Q32FinitePhysicalDouble E → Prop)
    (geometry : ∃ D, SeamCompatible D)
    (flow : Q32FiniteDoubleFlowLeaf E SeamCompatible) :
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
                Nonempty (FiniteMirrorUnfolding E surface μ F) := by
  exact q32_finite_mirror_unfolding_of_leaves E hGP SeamCompatible geometry (q32_finiteDoubleMeasure E) flow

#print axioms q32_finite_mirror_unfolding_of_geometry_and_flow
end Q32.Geometry
