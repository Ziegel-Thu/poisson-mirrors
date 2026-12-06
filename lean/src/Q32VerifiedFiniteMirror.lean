import Q32FoldActualTrace
import Lean

noncomputable section
open Set Topology MeasureTheory
open scoped NNReal Topology
namespace Q32.Geometry
open FlatSurface

theorem q32_verifiedFoldLeaf (E : MirrorEnvironment) [Finite E.Index] (hGP : GeneralPosition E) :
    Q32NonemptyFoldLeaf E hGP (q32_verifiedAtlasLeaf E hGP) := by
  intro hE q hq hU
  letI : Nonempty (q32_legacyEnvironment E).Index := hE
  letI : Fact (Q32Legacy.GeneralPosition (q32_legacyEnvironment E)) := ⟨q32_legacy_generalPosition E hGP⟩
  letI : Fact (IsOpen (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)) :=
    ⟨(q32_legacyEnvironment E).finite_vacantComponent_isOpen q⟩
  letI : Fact (IsConnected (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)) :=
    ⟨Q32Legacy.vacantComponent_connected hq⟩
  let A := q32_verifiedAtlasLeaf E hGP hE q hq hU
  let C := q32_verifiedDoubleCones E q
  letI := A.charts
  let S := q32_concreteDoubleSurface E q A C
  intro z hz hfull
  exact q32_actualFirstLift_globalTrace E q S A.first_sheet z hz.1
    ((q32_legacy_unbounded_iff E q hU z.1).mp hz) hfull

theorem q32_verified_finite_mirror_unfolding (E : MirrorEnvironment) [Finite E.Index]
    (hGP : GeneralPosition E) :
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
  q32_finite_unfolding_of_atlas_and_fold E hGP
    (q32_verifiedAtlasLeaf E hGP) (q32_verifiedFoldLeaf E hGP)

#print axioms q32_verifiedFoldLeaf
#print axioms q32_verified_finite_mirror_unfolding
end Q32.Geometry

open Lean Meta Elab Command
open Q32.Geometry

run_cmd liftTermElabM do
  let old ← whnf (← mkConstWithFreshMVarLevels ``q32FiniteMirrorOriginalSignature)
  let new ← mkConstWithFreshMVarLevels ``q32_verified_finite_mirror_unfolding
  unless (← isDefEq old (← inferType new)) do
    throwError "The proved theorem changed the original finite-mirror type."
  let allowed := [``propext,``Classical.choice,``Quot.sound]
  for axiomName in (← Lean.collectAxioms ``q32_verified_finite_mirror_unfolding) do
    unless allowed.contains axiomName do
      throwError "Unapproved axiom in verified finite mirror: {axiomName}."
  logInfo "Exact original finite-mirror statement proved, with only standard Lean axioms."
