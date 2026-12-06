import Q32NonemptyDoubleAssembly
import Lean

noncomputable section
open Set Topology MeasureTheory
open scoped Topology NNReal
namespace Q32.Geometry
open FlatSurface

section Concrete
variable (E : MirrorEnvironment) [Finite E.Index]
  [Nonempty (q32_legacyEnvironment E).Index] [Fact (Q32Legacy.GeneralPosition (q32_legacyEnvironment E))]
  (q : Plane)
  [Fact (IsOpen (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q))]
  [Fact (IsConnected (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q))]
set_option hygiene false in
local notation "Y" => Q32Legacy.MirrorDouble (q32_legacyEnvironment E) q
set_option hygiene false in
local notation "N" => Q32Legacy.q32_actualDoubleSingular (q32_legacyEnvironment E) q

/-- Genuine regular charts and the oriented ends on the already constructed
metric double. Its finite singular set and fold are fixed, not existential. -/
structure Q32NonemptyDoubleAtlas where
  charts : ChartedSpace Plane (RegularPart Y N)
  flat : letI := charts; OrientedFlatAtlas (RegularPart Y N)
  local_metric : letI := charts
    ∀ e ∈ atlas Plane (RegularPart Y N), ∀ x ∈ e.source,
      ∃ V : Set (RegularPart Y N), IsOpen V ∧ x ∈ V ∧ V ⊆ e.source ∧
        Isometry (fun y : V => e y)
  ends : letI := charts; PlaneEnds Y N
  first_sheet : letI := charts
    Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q ∈ atlas Plane (RegularPart Y N)

def Q32NonemptyDoubleCones : Type :=
  ∀ p : {x : Y // x ∈ N}, ConeBall Y N p

def q32_concreteDoubleSurface
    (A : Q32NonemptyDoubleAtlas E q) (C : Q32NonemptyDoubleCones E q) :
    letI := A.charts
    EuclideanConeSurface Y N := by
  letI := A.charts
  exact {
    proper := inferInstance
    connected := Q32Legacy.mirrorDouble_connectedSpace (q32_legacyEnvironment E) q
    intrinsic := Q32Legacy.mirrorDouble_near_minimal_path (q32_legacyEnvironment E) q
    regularFlat := A.flat
    regular_local_metric := A.local_metric
    cone := C
    ends := A.ends }

def q32_concreteFiniteDouble
    (hU : ¬ Bornology.IsBounded (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q))
    (A : Q32NonemptyDoubleAtlas E q) (C : Q32NonemptyDoubleCones E q) :
    Q32FinitePhysicalDouble E :=
  letI := A.charts
  q32_assemble_nonemptyDouble E q hU (q32_concreteDoubleSurface E q A C) A.first_sheet

end Concrete

def Q32NonemptyConcreteLeaf (E : MirrorEnvironment) [Finite E.Index]
    (hGP : GeneralPosition E) : Prop :=
  ∀ (hE : Nonempty E.Index) (q : Plane)
    (hq : q ∈ (q32_legacyEnvironment E).vacant)
    (hU : ¬ Bornology.IsBounded (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)),
  letI : Nonempty (q32_legacyEnvironment E).Index := hE
  letI : Fact (Q32Legacy.GeneralPosition (q32_legacyEnvironment E)) := ⟨q32_legacy_generalPosition E hGP⟩
  letI : Fact (IsOpen (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)) :=
    ⟨(q32_legacyEnvironment E).finite_vacantComponent_isOpen q⟩
  letI : Fact (IsConnected (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)) :=
    ⟨Q32Legacy.vacantComponent_connected hq⟩
  ∃ (A : Q32NonemptyDoubleAtlas E q) (C : Q32NonemptyDoubleCones E q),
    Q32FiniteDoubleFoldedPath (q32_concreteFiniteDouble E q hU A C)

theorem q32_finite_unfolding_of_concrete_atlas_cones_and_fold
    (E : MirrorEnvironment) [Finite E.Index] (hGP : GeneralPosition E)
    (geometry : Q32NonemptyConcreteLeaf E hGP) :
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
  apply q32_finite_unfolding_of_nonempty_geometry E hGP
  intro hE
  obtain ⟨q,hq,hU⟩ := (q32_legacyEnvironment E).finite_exists_unbounded_vacantComponent
  letI : Nonempty (q32_legacyEnvironment E).Index := hE
  letI : Fact (Q32Legacy.GeneralPosition (q32_legacyEnvironment E)) := ⟨q32_legacy_generalPosition E hGP⟩
  letI : Fact (IsOpen (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)) :=
    ⟨(q32_legacyEnvironment E).finite_vacantComponent_isOpen q⟩
  letI : Fact (IsConnected (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)) :=
    ⟨Q32Legacy.vacantComponent_connected hq⟩
  obtain ⟨A,C,hF⟩ := geometry hE q hq hU
  exact ⟨q32_concreteFiniteDouble E q hU A C,hF⟩

#print axioms q32_concreteDoubleSurface
#print axioms q32_concreteFiniteDouble
#print axioms q32_finite_unfolding_of_concrete_atlas_cones_and_fold
end Q32.Geometry

open Lean Meta Elab Command
open Q32.Geometry

run_cmd liftTermElabM do
  let orig ← whnf (← mkConstWithFreshMVarLevels ``q32FiniteMirrorOriginalSignature)
  let comp ← mkConstWithFreshMVarLevels ``q32_finite_unfolding_of_concrete_atlas_cones_and_fold
  forallTelescope orig fun xs goal => do
    let compGoal ← inferType (mkAppN comp xs)
    forallTelescope compGoal fun leaves composed => do
      unless leaves.size == 1 do
        throwError "Expected one concrete nonempty geometry leaf"
      unless (← isDefEq goal composed) do
        throwError "Concrete nonempty geometry does not imply the unchanged parent"
      logInfo "Exact finite-mirror parent verified from oriented atlas, cone balls and folded trace on the fixed actual metric double."
