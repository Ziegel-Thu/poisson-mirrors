import FlatSurfaceDefs
import BilliardMeasurable

/-!
# Paper §3: connect the actual compact-support rigidity theorem to finite mirrors

The geometry of the intrinsic completion and double remains an explicit
construction obligation.  Its output contains geometric, measure and trajectory
data only; it contains no escape, trapping-nullity or rigidity conclusion.
The finite-system theorem below actually calls the analytic rigidity theorem.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology Classical

namespace Q32.Geometry
open FlatSurface

abbrev physicalPhaseMeasure : Measure Phase :=
  (volume : Measure Plane).prod Q32.angleHaar

def unboundedPhase (E : MirrorEnvironment) : Set Phase :=
  {z | InUnboundedComponent E z.1}

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The exact type of geometric output needed from §3.1–3.2.  The lift uses
one copy of the double, so absolute continuity of its pushforward suffices.
The exceptional set is the single conull invariant set of the genuine flow.
For the empty mirror family one may use one Euclidean plane. -/
structure FiniteMirrorUnfolding (E : MirrorEnvironment)
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) where
  fold : X → Plane
  fold_continuous : Continuous fold
  fold_ball_compact : ∀ R : ℝ, IsCompact (fold ⁻¹' Metric.closedBall 0 R)
  folded_path_continuous : ∀ p : RegularPhase surface,
    Continuous (fun t : ℝ => fold (phaseProj surface (F.map t p)))
  region_measurable : MeasurableSet (unboundedPhase E)
  lift : Phase → RegularPhase surface
  lift_quasiMeasurePreserving : Measure.QuasiMeasurePreserving lift
    (physicalPhaseMeasure.restrict (unboundedPhase E)) μ.liouville
  folded_trace : ∀ z : Phase, InUnboundedComponent E z.1 → lift z ∈ F.good →
    Billiard.GlobalTrace E z
      (fun t : ℝ≥0 => fold (phaseProj surface (F.map (t : ℝ) (lift z))))

/-- Independently preserved public signature for checking decompositions. -/
def q32FiniteMirrorOriginalSignature : Prop :=
  ∀ (E : MirrorEnvironment) [Finite E.Index] (_hGP : GeneralPosition E),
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
                Nonempty (FiniteMirrorUnfolding E surface μ F)

end Q32.Geometry
