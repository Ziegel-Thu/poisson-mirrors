import Q32ActualFirstSheetChart
import GeometryFiniteVacancy

noncomputable section
open Classical Set Topology MeasureTheory
open scoped Topology NNReal
namespace Q32.Geometry
open FlatSurface

theorem q32_legacy_unbounded_iff (E : MirrorEnvironment) [Finite E.Index] (q : Plane)
    (hU : ¬ Bornology.IsBounded (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q))
    (x : Plane) :
    InUnboundedComponent E x ↔ x ∈ Q32Legacy.vacantComponent (q32_legacyEnvironment E) q := by
  let L := q32_legacyEnvironment E
  constructor
  · rintro ⟨hx,hxU⟩
    have hxv : x ∈ L.vacant := by simpa [L] using hx
    have hxb : ¬ Bornology.IsBounded (Q32Legacy.vacantComponent L x) := by
      simpa [L] using hxU
    have heq := L.finite_unbounded_vacantComponent_eq x q hxb hU
    rw [← heq]
    exact mem_connectedComponentIn hxv
  · intro hx
    have hv : x ∈ E.vacant := by
      simpa [L] using Q32Legacy.vacantComponent_subset L q hx
    refine ⟨hv,?_⟩
    have hqe : Q32Legacy.vacantComponent L x = Q32Legacy.vacantComponent L q :=
      (connectedComponentIn_eq hx).symm
    have hb : ¬ Bornology.IsBounded (Q32Legacy.vacantComponent L x) := hqe.symm ▸ hU
    simpa [L] using hb

section Assembling

variable (E : MirrorEnvironment) [Finite E.Index]
  [Nonempty (q32_legacyEnvironment E).Index] [Fact (Q32Legacy.GeneralPosition (q32_legacyEnvironment E))]
  (q : Plane)
  [Fact (IsOpen (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q))]
  [Fact (IsConnected (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q))]


variable [ChartedSpace Plane (RegularPart (Q32Legacy.MirrorDouble (q32_legacyEnvironment E) q) (Q32Legacy.q32_actualDoubleSingular (q32_legacyEnvironment E) q))]

def q32_liftViaFirstChart (S : EuclideanConeSurface (Q32Legacy.MirrorDouble (q32_legacyEnvironment E) q) (Q32Legacy.q32_actualDoubleSingular (q32_legacyEnvironment E) q))
    (h : (Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q) ∈ atlas Plane (RegularPart (Q32Legacy.MirrorDouble (q32_legacyEnvironment E) q) (Q32Legacy.q32_actualDoubleSingular (q32_legacyEnvironment E) q))) (z : Phase) : RegularPhase S :=
  let e : DirectionChart (RegularPart (Q32Legacy.MirrorDouble (q32_legacyEnvironment E) q) (Q32Legacy.q32_actualDoubleSingular (q32_legacyEnvironment E) q)) := ⟨(Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q),h⟩
  directionMk S.regularFlat e ((Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q).symm z.1)
    (by
      change Q32Legacy.q32_actualFirstSheetInv (q32_legacyEnvironment E) q z.1 ∈ range (Q32Legacy.q32_actualFirstSheetReg (q32_legacyEnvironment E) q)
      unfold Q32Legacy.q32_actualFirstSheetInv
      split <;> exact mem_range_self _) z.2

theorem q32_liftViaFirstChart_measurable (S : EuclideanConeSurface (Q32Legacy.MirrorDouble (q32_legacyEnvironment E) q) (Q32Legacy.q32_actualDoubleSingular (q32_legacyEnvironment E) q))
    (h : (Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q) ∈ atlas Plane (RegularPart (Q32Legacy.MirrorDouble (q32_legacyEnvironment E) q) (Q32Legacy.q32_actualDoubleSingular (q32_legacyEnvironment E) q))) :
    Measurable (q32_liftViaFirstChart E q S h) := by
  let e : DirectionChart (RegularPart (Q32Legacy.MirrorDouble (q32_legacyEnvironment E) q) (Q32Legacy.q32_actualDoubleSingular (q32_legacyEnvironment E) q)) := ⟨(Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q),h⟩
  let D := {z : Phase | z.1 ∈ (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)}
  have hD : IsOpen D := (Fact.out : IsOpen (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)).preimage continuous_fst
  have hpair (z : Phase) : (Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q).symm z.1 ∈ e.val.source := by
    change Q32Legacy.q32_actualFirstSheetInv (q32_legacyEnvironment E) q z.1 ∈ range (Q32Legacy.q32_actualFirstSheetReg (q32_legacyEnvironment E) q)
    unfold Q32Legacy.q32_actualFirstSheetInv
    split <;> exact mem_range_self _
  have heval : q32_liftViaFirstChart E q S h =
      fun z => directionChartMap S.regularFlat e (⟨(Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q).symm z.1,hpair z⟩,z.2) := rfl
  have hconst : ContinuousOn (fun z : Phase => (Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q).symm z.1) D :=
    (Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q).symm.continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz)
  have h1 : ContinuousOn (q32_liftViaFirstChart E q S h) D := by
    rw [heval,continuousOn_iff_continuous_restrict]
    exact (directionChartMap_continuous S.regularFlat e).comp
      ((hconst.restrict.subtype_mk _).prodMk (continuous_snd.comp continuous_subtype_val))
  have h2 : ContinuousOn (q32_liftViaFirstChart E q S h) Dᶜ := by
    let p₀ : (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q) := Classical.choice (Fact.out : IsConnected (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)).nonempty.to_subtype
    apply ContinuousOn.congr
      ((directionChartMap_continuous S.regularFlat e).comp
        (continuous_const.prodMk continuous_snd)).continuousOn
    intro z hz
    have hn : z.1 ∉ (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q) := hz
    rw [heval]
    change directionChartMap S.regularFlat e
      (⟨Q32Legacy.q32_actualFirstSheetInv (q32_legacyEnvironment E) q z.1,hpair z⟩,z.2) =
        directionChartMap S.regularFlat e (⟨Q32Legacy.q32_actualFirstSheetReg (q32_legacyEnvironment E) q p₀,mem_range_self _⟩,z.2)
    have heq : Q32Legacy.q32_actualFirstSheetInv (q32_legacyEnvironment E) q z.1 = Q32Legacy.q32_actualFirstSheetReg (q32_legacyEnvironment E) q p₀ :=
      dif_neg hn
    exact congrArg (fun x : e.val.source => directionChartMap S.regularFlat e (x,z.2))
      (Subtype.ext heq)
  have hp := h1.measurable_piecewise h2 hD.measurableSet
  simpa [Set.piecewise_same] using hp

/-- Once the oriented cone atlas on the actual double is built and contains
its first-sheet chart, the physical lift is canonical, with no additional
measurability or local coordinate obligations. -/
def q32_assemble_nonemptyDouble
    (hU : ¬ Bornology.IsBounded (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q))
    (S : EuclideanConeSurface (Q32Legacy.MirrorDouble (q32_legacyEnvironment E) q) (Q32Legacy.q32_actualDoubleSingular (q32_legacyEnvironment E) q)) (hFst : (Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q) ∈ atlas Plane (RegularPart (Q32Legacy.MirrorDouble (q32_legacyEnvironment E) q) (Q32Legacy.q32_actualDoubleSingular (q32_legacyEnvironment E) q))) :
    Q32FinitePhysicalDouble E where
  X := (Q32Legacy.MirrorDouble (q32_legacyEnvironment E) q)
  metric := inferInstance
  singular := (Q32Legacy.q32_actualDoubleSingular (q32_legacyEnvironment E) q)
  charts := inferInstance
  surface := S
  fold := Q32Legacy.mirrorDoubleFold (q32_legacyEnvironment E) q
  fold_continuous := (Q32Legacy.mirrorDoubleFold_lipschitz (q32_legacyEnvironment E) q).continuous
  fold_ball_compact := fun R =>
    Q32Legacy.mirrorDouble_isCompact_fold_preimage (q32_legacyEnvironment E) q _ (isCompact_closedBall 0 R)
  region_measurable := by
    have h : unboundedPhase E = Prod.fst ⁻¹' (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q) := by
      ext z
      exact q32_legacy_unbounded_iff E q hU z.1
    rw [h]
    exact measurable_fst ((Fact.out : IsOpen (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)).measurableSet)
  lift := q32_liftViaFirstChart E q S hFst
  lift_measurable := q32_liftViaFirstChart_measurable E q S hFst
  fold_lift := by
    intro z hz
    have hu := (q32_legacy_unbounded_iff E q hU z.1).mp hz
    let e : DirectionChart (RegularPart (Q32Legacy.MirrorDouble (q32_legacyEnvironment E) q) (Q32Legacy.q32_actualDoubleSingular (q32_legacyEnvironment E) q)) := ⟨(Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q),hFst⟩
    change Q32Legacy.mirrorDoubleFold (q32_legacyEnvironment E) q (phaseProj S (q32_liftViaFirstChart E q S hFst z)) = z.1
    change Q32Legacy.mirrorDoubleFold (q32_legacyEnvironment E) q ((directionProj S.regularFlat
      (directionMk S.regularFlat e ((Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q).symm z.1) _ z.2)).val) = z.1
    rw [directionProj_mk]
    exact (Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q).right_inv hu
  lift_local_charts := by
    intro x hx
    refine ⟨(Q32Legacy.vacantComponent (q32_legacyEnvironment E) q),Fact.out,(q32_legacy_unbounded_iff E q hU x).mp hx,
      fun y hy => (q32_legacy_unbounded_iff E q hU y).mpr hy,⟨(Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q),hFst⟩,OrientedRigidMotion.one,?_⟩
    intro y hy
    refine ⟨by rw [OrientedRigidMotion.one_apply]; exact hy,fun θ => ?_⟩
    change q32_liftViaFirstChart E q S hFst (y,θ) =
      directionMk S.regularFlat ⟨(Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q),hFst⟩ ((Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q).symm (OrientedRigidMotion.one.apply y)) _
        (θ+0)
    simp only [OrientedRigidMotion.one_apply,add_zero]
    rfl

#print axioms q32_legacy_unbounded_iff
#print axioms q32_liftViaFirstChart_measurable
#print axioms q32_assemble_nonemptyDouble
end Assembling
end Q32.Geometry
