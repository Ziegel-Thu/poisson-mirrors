import Q32FiniteActualFlowFrontier
import GeometryPathLength

noncomputable section
open Set Topology MeasureTheory
open scoped Topology NNReal
namespace Q32.Geometry
open FlatSurface

abbrev Q32PlainRegular := RegularPart Plane (∅ : Finset Plane)

def q32_plainIsometry : Q32PlainRegular ≃ᵢ Plane where
  toFun := Subtype.val
  invFun := fun p => ⟨p,by simp⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  isometry_toFun := isometry_subtype_coe

def q32_plainChart : OpenPartialHomeomorph Q32PlainRegular Plane :=
  q32_plainIsometry.toHomeomorph.toOpenPartialHomeomorph

@[reducible] def q32_plainCharted : ChartedSpace Plane Q32PlainRegular where
  atlas := {q32_plainChart}
  chartAt := fun _ => q32_plainChart
  mem_chart_source := fun _ => mem_univ _
  chart_mem_atlas := fun _ => rfl

local instance : ChartedSpace Plane Q32PlainRegular := q32_plainCharted

def q32_plainDirectionChart : DirectionChart Q32PlainRegular := ⟨q32_plainChart,rfl⟩

private theorem plain_locallyRigid (f : OpenPartialHomeomorph Plane Plane)
    (heq : EqOn f id f.source) : LocallyOrientedRigid f f.source := by
  intro x hx
  exact ⟨f.source,f.open_source,hx,Subset.rfl,OrientedRigidMotion.one,
    fun y hy => (heq hy).trans (OrientedRigidMotion.one_apply y).symm⟩

theorem q32_plainOriented : OrientedFlatAtlas Q32PlainRegular where
  compatible := by
    intro e e' he he'
    have h1 : e = q32_plainChart := he
    have h2 : e' = q32_plainChart := he'
    subst e
    subst e'
    apply (mem_orientedRigidGroupoid_iff _).mpr
    apply plain_locallyRigid
    intro y hy
    exact q32_plainChart.right_inv hy.1

def q32_plainOutside : Set Q32PlainRegular := {p | 1 < ‖p.val‖}

theorem q32_plainOutside_open : IsOpen q32_plainOutside :=
  isOpen_lt continuous_const continuous_subtype_val.norm

def q32_plainEndChart : OpenPartialHomeomorph Q32PlainRegular Plane :=
  q32_plainIsometry.toHomeomorph.toOpenPartialHomeomorphOfImageEq q32_plainOutside
    q32_plainOutside_open {p | 1 < ‖p‖} (by
      ext p
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      · intro hp
        exact ⟨q32_plainIsometry.symm p,hp,rfl⟩)

def q32_plainEnds : PlaneEnds Plane ∅ where
  count := 1
  count_pos := by decide
  core := Metric.closedBall 0 1
  core_compact := isCompact_closedBall _ _
  singular_in_core := by simp
  chart := fun _ => q32_plainEndChart
  radius := fun _ => 1
  radius_pos := fun _ => one_pos
  target_eq := fun _ => rfl
  source_disjoint := by
    intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  source_cover := by
    ext p
    change p ∈ (⋃ _ : Fin 1, q32_plainOutside) ↔ p.val ∉ Metric.closedBall 0 1
    simp [q32_plainOutside,Metric.mem_closedBall,dist_zero_right]
  local_metric := by
    intro i p hp
    exact ⟨q32_plainOutside,q32_plainOutside_open,hp,Subset.rfl,isometry_subtype_coe.comp isometry_subtype_coe⟩
  oriented := by
    intro i e he
    have h : e = q32_plainChart := he
    subst e
    apply plain_locallyRigid
    intro y hy
    change q32_plainChart (q32_plainChart.symm y) = y
    exact q32_plainChart.right_inv hy.1

def q32_plainSurface : EuclideanConeSurface Plane ∅ where
  proper := inferInstance
  connected := inferInstance
  intrinsic := by
    intro x y ε hε
    refine ⟨Path.segment x y,?_⟩
    change Q32Legacy.pathELength (Path.segment x y) ≤ _
    rw [Q32Legacy.pathELength_segment]
    exact le_self_add
  regularFlat := q32_plainOriented
  regular_local_metric := by
    intro e he p hp
    have h : e = q32_plainChart := he
    subst e
    exact ⟨univ,isOpen_univ,mem_univ _,Subset.rfl,isometry_subtype_coe.comp isometry_subtype_coe⟩
  cone := fun p => False.elim (Finset.notMem_empty p.val p.property)
  ends := q32_plainEnds

theorem q32_emptyMirrors (E : MirrorEnvironment) [IsEmpty E.Index] : E.mirrors = ∅ := by
  ext p
  simp [MirrorEnvironment.mirrors]

theorem q32_emptyInUnbounded (E : MirrorEnvironment) [IsEmpty E.Index] (x : Plane) :
    InUnboundedComponent E x := by
  have hv : E.vacant = univ := by simp [MirrorEnvironment.vacant,q32_emptyMirrors E]
  refine ⟨by rw [hv]; trivial,?_⟩
  rw [vacantComponent,hv,connectedComponentIn_univ,PreconnectedSpace.connectedComponent_eq_univ]
  exact NormedSpace.unbounded_univ ℝ Plane

def q32_plainLift (z : Phase) : RegularPhase q32_plainSurface :=
  directionMk q32_plainSurface.regularFlat q32_plainDirectionChart
    (q32_plainIsometry.symm z.1) (mem_univ _) z.2

theorem q32_plainLift_measurable : Measurable q32_plainLift := by
  have hfirst : Continuous (fun z : Phase =>
      (⟨q32_plainIsometry.symm z.1,mem_univ _⟩ : q32_plainDirectionChart.val.source)) :=
    (q32_plainIsometry.symm.continuous.comp continuous_fst).subtype_mk _
  have hpair : Continuous (fun z : Phase =>
      ((⟨q32_plainIsometry.symm z.1, mem_univ _⟩ : q32_plainDirectionChart.val.source),z.2)) :=
    hfirst.prodMk continuous_snd
  exact ((directionChartMap_continuous q32_plainSurface.regularFlat q32_plainDirectionChart).comp hpair).measurable

def q32_emptyPhysicalDouble (E : MirrorEnvironment) [IsEmpty E.Index] :
    Q32FinitePhysicalDouble E where
  X := Plane
  metric := inferInstance
  singular := ∅
  charts := q32_plainCharted
  surface := q32_plainSurface
  fold := id
  fold_continuous := continuous_id
  fold_ball_compact := fun R => isCompact_closedBall 0 R
  region_measurable := by
    have heq : unboundedPhase E = univ := by
      ext z
      exact ⟨fun _ => trivial,fun _ => q32_emptyInUnbounded E z.1⟩
    rw [heq]
    exact MeasurableSet.univ
  lift := q32_plainLift
  lift_measurable := q32_plainLift_measurable
  fold_lift := by
    intro z _
    exact congrArg Subtype.val
      (directionProj_mk q32_plainSurface.regularFlat q32_plainDirectionChart _ _ _)
  lift_local_charts := by
    intro x _
    refine ⟨univ,isOpen_univ,mem_univ _,fun y _ => q32_emptyInUnbounded E y,
      q32_plainDirectionChart,OrientedRigidMotion.one,?_⟩
    intro y _
    refine ⟨mem_univ _,fun θ => ?_⟩
    simp only [OrientedRigidMotion.one_apply]
    change q32_plainLift (y,θ) =
      directionMk q32_plainSurface.regularFlat q32_plainDirectionChart
        (q32_plainIsometry.symm y) (mem_univ _) (θ + 0)
    rw [add_zero]
    rfl

theorem q32_emptyFoldedPath (E : MirrorEnvironment) [IsEmpty E.Index] :
    Q32FiniteDoubleFoldedPath (q32_emptyPhysicalDouble E) := by
  intro z _ _
  have hcoord (r : ℝ) (hr : r ∈ (univ : Set ℝ)) :
      q32_plainDirectionChart.val (q32_plainIsometry.symm z.1) + r • directionVector z.2 ∈
        q32_plainDirectionChart.val.target := mem_univ _
  let p := q32_plainIsometry.symm z.1
  obtain ⟨hd,hp⟩ := q32_trajectory_chartInterval q32_plainSurface q32_plainDirectionChart p
    (mem_univ _) z.2 isOpen_univ ordConnected_univ (mem_univ _) hcoord
  have htrace (t : ℝ≥0) : phaseProj q32_plainSurface
      (q32ActualPartialMap q32_plainSurface t (q32_plainLift z)) = Billiard.ray z t := by
    have hdt : q32_plainLift z ∈ q32ActualPartialDomain q32_plainSurface t := hd (mem_univ _)
    rw [q32ActualPartialMap_on q32_plainSurface t _ hdt]
    have hpt := hp (mem_univ (t : ℝ))
    change q32_chartStep q32_plainSurface.regularFlat q32_plainDirectionChart p (mem_univ p) z.2 t =
      (q32SurfaceTrajectory q32_plainSurface (q32_plainLift z)).path t at hpt
    rw [← hpt]
    have he : q32_chartStep q32_plainSurface.regularFlat q32_plainDirectionChart p (mem_univ p) z.2 t =
        directionMk q32_plainSurface.regularFlat q32_plainDirectionChart
          (q32_plainIsometry.symm (Billiard.ray z t)) (mem_univ _) z.2 := by
      unfold q32_chartStep
      dsimp only
      rw [dif_pos (hcoord t (mem_univ _))]
      rfl
    rw [he]
    simp only [phaseProj,directionProj_mk]
    rfl
  have hvac : z.1 ∈ E.vacant := (q32_emptyInUnbounded E z.1).1
  refine ⟨hvac,fun _ => z,fun _ => 0,rfl,rfl,Or.inl ?_⟩
  refine ⟨0,?_ ,?_,?_,?_⟩
  · intro n hn
    omega
  · intro t ht hhit
    rw [q32_emptyMirrors E] at hhit
    exact hhit
  · intro n hn
    omega
  · intro t _
    change phaseProj q32_plainSurface
      (q32ActualPartialMap q32_plainSurface t (q32_plainLift z)) =
        Billiard.ray z ((t : ℝ) - ((0 : ℝ≥0) : ℝ))
    simpa only [NNReal.coe_zero,sub_zero] using htrace t

/-- Nonempty geometry is the only branch left once the exact empty family
and the genuine universal flow and measures have been implemented. -/
theorem q32_finite_unfolding_of_nonempty_geometry (E : MirrorEnvironment) [Finite E.Index]
    (hGP : GeneralPosition E)
    (geometry : Nonempty E.Index → ∃ D : Q32FinitePhysicalDouble E, Q32FiniteDoubleFoldedPath D) :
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
  apply q32_finite_unfolding_of_actual_geometry E hGP
  rcases isEmpty_or_nonempty E.Index with hE | hE
  · letI : IsEmpty E.Index := hE
    exact ⟨q32_emptyPhysicalDouble E,q32_emptyFoldedPath E⟩
  · exact geometry hE

#print axioms q32_emptyFoldedPath
#print axioms q32_finite_unfolding_of_nonempty_geometry
#print axioms q32_plainSurface
#print axioms q32_emptyPhysicalDouble
end Q32.Geometry
