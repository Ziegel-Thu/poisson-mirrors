import Q32EndpointHalfModel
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

def q32_verifiedDoubleCones : Q32NonemptyDoubleCones E q :=
  fun p => Classical.choice (Q32Legacy.q32_actual_all_liftedConeBalls (q32_legacyEnvironment E) q p)

end Concrete

/-- A genuine atlas producer for the fixed concrete, nonempty metric double. -/
def Q32NonemptyAtlasLeaf (E : MirrorEnvironment) [Finite E.Index] (hGP : GeneralPosition E) : Type :=
  ∀ (hE : Nonempty E.Index) (q : Plane)
    (hq : q ∈ (q32_legacyEnvironment E).vacant)
    (hU : ¬ Bornology.IsBounded (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)),
  letI : Nonempty (q32_legacyEnvironment E).Index := hE
  letI : Fact (Q32Legacy.GeneralPosition (q32_legacyEnvironment E)) := ⟨q32_legacy_generalPosition E hGP⟩
  letI : Fact (IsOpen (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)) :=
    ⟨(q32_legacyEnvironment E).finite_vacantComponent_isOpen q⟩
  letI : Fact (IsConnected (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)) :=
    ⟨Q32Legacy.vacantComponent_connected hq⟩
  Q32NonemptyDoubleAtlas E q

/-- The fold leaf is dependent on the chosen concrete atlas, not a stronger
claim for arbitrary atlas data, and uses the now-proved actual cone charts. -/
def Q32NonemptyFoldLeaf (E : MirrorEnvironment) [Finite E.Index] (hGP : GeneralPosition E)
    (A : Q32NonemptyAtlasLeaf E hGP) : Prop :=
  ∀ (hE : Nonempty E.Index) (q : Plane)
    (hq : q ∈ (q32_legacyEnvironment E).vacant)
    (hU : ¬ Bornology.IsBounded (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)),
  letI : Nonempty (q32_legacyEnvironment E).Index := hE
  letI : Fact (Q32Legacy.GeneralPosition (q32_legacyEnvironment E)) := ⟨q32_legacy_generalPosition E hGP⟩
  letI : Fact (IsOpen (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)) :=
    ⟨(q32_legacyEnvironment E).finite_vacantComponent_isOpen q⟩
  letI : Fact (IsConnected (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)) :=
    ⟨Q32Legacy.vacantComponent_connected hq⟩
  Q32FiniteDoubleFoldedPath (q32_concreteFiniteDouble E q hU (A hE q hq hU) (q32_verifiedDoubleCones E q))

theorem q32_finite_unfolding_of_atlas_and_fold
    (E : MirrorEnvironment) [Finite E.Index] (hGP : GeneralPosition E)
    (A : Q32NonemptyAtlasLeaf E hGP) (fold : Q32NonemptyFoldLeaf E hGP A) :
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
  apply q32_finite_unfolding_of_concrete_atlas_cones_and_fold E hGP
  intro hE q hq hU
  letI : Nonempty (q32_legacyEnvironment E).Index := hE
  letI : Fact (Q32Legacy.GeneralPosition (q32_legacyEnvironment E)) := ⟨q32_legacy_generalPosition E hGP⟩
  letI : Fact (IsOpen (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)) :=
    ⟨(q32_legacyEnvironment E).finite_vacantComponent_isOpen q⟩
  letI : Fact (IsConnected (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)) :=
    ⟨Q32Legacy.vacantComponent_connected hq⟩
  exact ⟨A hE q hq hU,q32_verifiedDoubleCones E q,fold hE q hq hU⟩

#print axioms q32_verifiedDoubleCones
#print axioms q32_finite_unfolding_of_atlas_and_fold
end Q32.Geometry

open Lean Meta Elab Command
open Q32.Geometry
run_cmd liftTermElabM do
  let orig ← whnf (← mkConstWithFreshMVarLevels ``q32FiniteMirrorOriginalSignature)
  let comp ← mkConstWithFreshMVarLevels ``q32_finite_unfolding_of_atlas_and_fold
  forallTelescope orig fun xs goal => do
    forallTelescope (← inferType (mkAppN comp xs)) fun leaves result => do
      unless leaves.size == 2 do throwError "Expected two remaining finite-mirror leaves."
      unless (← isDefEq goal result) do throwError "Atlas and fold do not compose to the exact original."
      logInfo "Original finite-mirror target verified from only the chosen atlas and its folded trace. Cone geometry is discharged."
