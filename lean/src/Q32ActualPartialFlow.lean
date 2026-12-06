import Q32ActualJointFlow

noncomputable section
open Classical Set Filter Topology MeasureTheory
open scoped Topology
namespace Q32.FlatSurface

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

abbrev q32SurfaceTrajectory (S : EuclideanConeSurface X sing) (z : RegularPhase S) :=
  q32MaximalTrajectory (q32_chartTrajectory_seed S.regularFlat) z

def q32ActualPartialDomain (S : EuclideanConeSurface X sing) (t : ℝ) : Set (RegularPhase S) :=
  {z | t ∈ (q32SurfaceTrajectory S z).I}

def q32ActualPartialMap (S : EuclideanConeSurface X sing) (t : ℝ) (z : RegularPhase S) :
    RegularPhase S := if z ∈ q32ActualPartialDomain S t then (q32SurfaceTrajectory S z).path t else z

theorem q32ActualPartialMap_on (S : EuclideanConeSurface X sing) (t : ℝ)
    (z : RegularPhase S) (hz : z ∈ q32ActualPartialDomain S t) :
    q32ActualPartialMap S t z = (q32SurfaceTrajectory S z).path t :=
  if_pos hz

theorem q32ActualPartialDomain_open (S : EuclideanConeSurface X sing) (t : ℝ) :
    IsOpen (q32ActualPartialDomain S t) :=
  (q32_actual_trajectory_open_continuous S.regularFlat).1.preimage
    (continuous_const.prodMk continuous_id)

theorem q32ActualPartialMap_measurable (S : EuclideanConeSurface X sing) :
    Measurable (Function.uncurry (q32ActualPartialMap S)) := by
  let D := q32TrajectoryDomain (q32_chartTrajectory_seed S.regularFlat)
  have hD := q32_actual_trajectory_open_continuous S.regularFlat
  change Measurable (D.piecewise (q32TrajectoryEval (q32_chartTrajectory_seed S.regularFlat)) Prod.snd)
  exact hD.2.measurable_piecewise continuous_snd.continuousOn hD.1.measurableSet

theorem q32ActualPartialTrajectory_germ (S : EuclideanConeSurface X sing)
    (e : DirectionChart (RegularPart X sing)) (p : RegularPart X sing)
    (hp : p ∈ e.val.source) (θ : Direction) :
    ∀ᶠ t : ℝ in 𝓝 0, directionMk S.regularFlat e p hp θ ∈ q32ActualPartialDomain S t ∧
      q32ActualPartialMap S t (directionMk S.regularFlat e p hp θ) =
      q32_chartStep S.regularFlat e p hp θ t ∧
      e.val p + t • directionVector θ ∈ e.val.target := by
  let z := directionMk S.regularFlat e p hp θ
  let T := q32SurfaceTrajectory S z
  have hD : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ T.I := T.open_I.mem_nhds T.zero_I
  have hg : ∀ᶠ t : ℝ in 𝓝 0, T.path t = q32_chartKernel S.regularFlat t z := by
    simpa only [sub_zero,T.initial] using T.local_step 0 T.zero_I
  have ht : ∀ᶠ t : ℝ in 𝓝 0, e.val p + t • directionVector θ ∈ e.val.target := by
    have hc : Continuous (fun t : ℝ => e.val p + t • directionVector θ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    apply hc.continuousAt.preimage_mem_nhds (e.val.open_target.mem_nhds _)
    simpa using e.val.map_source hp
  filter_upwards [hD,hg, q32_chartKernel_germ S.regularFlat e p hp θ,ht] with t hd hg he ht
  exact ⟨hd,(q32ActualPartialMap_on S t z hd).trans (hg.trans he),ht⟩

def Q32ActualRestrictedLiouville (S : EuclideanConeSurface X sing)
    (μ : FlatMeasures S.regularFlat) : Prop :=
  ∀ t, Measure.map (q32ActualPartialMap S t) (μ.liouville.restrict (q32ActualPartialDomain S t)) =
    μ.liouville.restrict (q32ActualPartialDomain S (-t))

/-- Only restricted Liouville transport remains for the partial-flow
object; the underlying trajectories are the genuine atlas trajectories. -/
def q32_actualPartialConeFlow (S : EuclideanConeSurface X sing)
    (μ : FlatMeasures S.regularFlat) (hμ : Q32ActualRestrictedLiouville S μ) :
    Q32PartialConeFlow S μ where
  domain := q32ActualPartialDomain S
  map := q32ActualPartialMap S
  domain_measurable := fun t => (q32ActualPartialDomain_open S t).measurableSet
  map_measurable := q32ActualPartialMap_measurable S
  domain_zero := by
    ext z
    exact ⟨fun _ => trivial,fun _ => (q32SurfaceTrajectory S z).zero_I⟩
  map_zero := fun z => (q32ActualPartialMap_on S 0 z (q32SurfaceTrajectory S z).zero_I).trans
    (q32SurfaceTrajectory S z).initial
  domain_interval := by
    intro s t hs z hz
    let T := q32SurfaceTrajectory S z
    change t ∈ T.I at hz
    change s ∈ T.I
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hs
      exact T.interval.out T.zero_I hz hs
    · rw [uIcc_of_ge ht] at hs
      exact T.interval.out hz T.zero_I hs
  domain_comp := by
    intro s t z hz
    have hrel := q32_maximalTrajectory_transition (q32_chartTrajectory_seed S.regularFlat) z t hz
    rw [q32ActualPartialMap_on S t z hz]
    exact hrel.1 s
  map_comp := by
    intro s t z hz hst
    rw [q32ActualPartialMap_on S (s+t) z hst,q32ActualPartialMap_on S t z hz]
    have hrel := q32_maximalTrajectory_transition (q32_chartTrajectory_seed S.regularFlat) z t hz
    rw [q32ActualPartialMap_on S s _ ((hrel.1 s).mp hst)]
    exact hrel.2 s hst
  map_measure := hμ
  local_straight := by
    intro e p hp θ _
    obtain ⟨ε,hε,hg⟩ := Metric.eventually_nhds_iff.mp
      (q32ActualPartialTrajectory_germ S e p hp θ)
    refine ⟨ε,hε,?_⟩
    intro t ht
    obtain ⟨_,hmap,hcoord⟩ := hg (by simpa [Real.dist_eq] using ht)
    let w := e.val p + t • directionVector θ
    exact ⟨e.val.symm w,e.val.map_target hcoord,hmap.trans (dif_pos hcoord),
      e.val.right_inv hcoord⟩

#print axioms q32ActualPartialMap_measurable
#print axioms q32ActualPartialTrajectory_germ
#print axioms q32_actualPartialConeFlow
end Q32.FlatSurface
