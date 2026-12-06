import FiniteEscapeBase
import Q32ChartIncrementGluing

noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace Q32.Geometry
open FlatSurface FourierParallel

/-- Actual geometric witness, retaining the physical first-sheet lift.
The chart certificate records its oriented rigid action at every physical
base point in the unbounded component. No measured invariance or flow is
assumed by this geometric layer. -/
structure Q32FinitePhysicalDouble (E : MirrorEnvironment) where
  X : Type
  metric : MetricSpace X
  singular : Finset X
  charts : letI := metric
    ChartedSpace Plane (RegularPart X singular)
  surface : letI := metric; letI := charts
    EuclideanConeSurface X singular
  fold : X → Plane
  fold_continuous : letI := metric
    Continuous fold
  fold_ball_compact : letI := metric
    ∀ R : ℝ, IsCompact (fold ⁻¹' Metric.closedBall 0 R)
  region_measurable : MeasurableSet (unboundedPhase E)
  lift : letI := metric; letI := charts
    Phase → RegularPhase surface
  lift_measurable : letI := metric; letI := charts
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    letI : ProperSpace X := surface.proper
    Measurable lift
  fold_lift : letI := metric; letI := charts
    ∀ z : Phase, InUnboundedComponent E z.1 → fold (phaseProj surface (lift z)) = z.1
  lift_local_charts : letI := metric; letI := charts
    ∀ x : Plane, InUnboundedComponent E x →
      ∃ V : Set Plane, IsOpen V ∧ x ∈ V ∧
        (∀ y ∈ V, InUnboundedComponent E y) ∧
      ∃ c : DirectionChart (RegularPart X singular), ∃ R : OrientedRigidMotion,
        ∀ y ∈ V, ∃ h : R.apply y ∈ c.val.target,
          ∀ θ : Direction, lift (y,θ) =
            directionMk surface.regularFlat c (c.val.symm (R.apply y)) (c.val.map_target h)
              (θ + R.angle)

def Q32FiniteDoubleMeasureLeaf (E : MirrorEnvironment) : Prop :=
  ∀ D : Q32FinitePhysicalDouble E,
    letI := D.metric
    letI := D.charts
    letI : MeasurableSpace D.X := borel D.X
    letI : BorelSpace D.X := ⟨rfl⟩
    ∃ μ : FlatMeasures D.surface.regularFlat,
      Measure.QuasiMeasurePreserving D.lift (physicalPhaseMeasure.restrict (unboundedPhase E)) μ.liouville

/-- Separate exact seam/corner compatibility from the finished metric and
first-sheet fields. The predicate certifies the geometry, not an escape
conclusion; passing it explicitly avoids asserting a flow theorem for an
arbitrary continuous fold that happens to have the same metric type. -/
def Q32FiniteDoubleFlowLeaf (E : MirrorEnvironment)
    (SeamCompatible : Q32FinitePhysicalDouble E → Prop) : Prop :=
  ∀ (D : Q32FinitePhysicalDouble E), SeamCompatible D →
    letI := D.metric
    letI := D.charts
    letI : MeasurableSpace D.X := borel D.X
    letI : BorelSpace D.X := ⟨rfl⟩
    ∀ μ : FlatMeasures D.surface.regularFlat,
      ∃ F : RegularGeodesicFlow D.surface μ,
        ∀ z : Phase, InUnboundedComponent E z.1 → D.lift z ∈ F.good →
          Billiard.GlobalTrace E z
            (fun t : ℝ≥0 => D.fold (phaseProj D.surface (F.map (t : ℝ) (D.lift z))))

theorem q32_finite_mirror_unfolding_of_leaves (E : MirrorEnvironment) [Finite E.Index]
    (_hGP : GeneralPosition E)
    (SeamCompatible : Q32FinitePhysicalDouble E → Prop)
    (geometry : ∃ D, SeamCompatible D)
    (measure : Q32FiniteDoubleMeasureLeaf E)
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
  obtain ⟨D,hD⟩ := geometry
  letI := D.metric
  letI := D.charts
  letI : MeasurableSpace D.X := borel D.X
  letI : BorelSpace D.X := ⟨rfl⟩
  obtain ⟨μ,hμ⟩ := measure D
  obtain ⟨F,hF⟩ := flow D hD μ
  refine ⟨D.X,D.metric,D.singular,D.charts,D.surface,μ,F,⟨{
    fold := D.fold, fold_continuous := D.fold_continuous, fold_ball_compact := D.fold_ball_compact
    folded_path_continuous := ?_
    region_measurable := D.region_measurable, lift := D.lift
    lift_quasiMeasurePreserving := hμ, folded_trace := hF }⟩⟩
  intro p
  by_cases hp : p ∈ F.good
  · exact D.fold_continuous.comp (continuous_subtype_val.comp
      (q32_good_flow_base_continuous D.surface μ F p hp))
  · have heq : (fun t : ℝ => D.fold (phaseProj D.surface (F.map t p))) = fun _ => D.fold (phaseProj D.surface p) :=
      funext fun t => by rw [F.bad_fixed t p hp]
    rw [heq]
    exact continuous_const

#print axioms q32_finite_mirror_unfolding_of_leaves
end Q32.Geometry
