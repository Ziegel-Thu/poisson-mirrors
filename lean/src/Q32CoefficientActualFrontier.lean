import Q32CoefficientActualApproximant
import Q32CoefficientLocalSmoothing
import Q32ActualFlowLiouville

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The remaining fixed-scale leaf is only about the derivatives of the
explicit χδ Sδ a. The good input is merely locally invariant. The separate
Stokes leaf is not mixed into this derivative and shell calculation. -/
def Q32ActualCutoffFieldsLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (K : Set X) : Prop :=
  ∃ R A ε : ℝ, 0 < R ∧ 0 ≤ A ∧ 0 < ε ∧
    ∀ (δ : ℝ), 0 < δ → δ < ε →
      (∀ p : {x : X // x ∈ sing}, (R+1)*δ < (surface.cone p).radius) →
      ∀ (a : PhaseL2 surface μ) (H : ℝ), 0 ≤ H →
        (∀ᵐ z ∂μ.liouville, ‖a z‖ ≤ H) →
        (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → a z = 0) →
        HasLocalTransport surface a 0 →
        ∃ (Xw Yw : PhaseL2 surface μ) (P B : ℤ → PhaseL2 surface μ),
          HasFourierWeakDerivatives surface μ (q32RadialApproximant surface μ F R δ a) P B ∧
          (∀ j, angularProjection surface μ (j+1) Xw = P j + B (j+2)) ∧
          (∀ j, angularProjection surface μ (j+1) Yw =
            Complex.I • (P j - B (j+2))) ∧
          (∀ᵐ z ∂μ.liouville, phaseProj surface z ∈ q32CoefficientTube sing (R+1) δ →
            ‖Xw z‖ ≤ (A*H)/δ) ∧
          (∀ᵐ z ∂μ.liouville, phaseProj surface z ∈ q32CoefficientTube sing (R+1) δ →
            ‖Yw z‖ ≤ (A*H)/δ) ∧
          (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ q32CoefficientTube sing (R+1) δ →
            Xw z = 0)

theorem q32_tubeFieldLeaf_of_actualCutoffFields (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (K : Set X) (hK : IsCompact K) (hFields : Q32ActualCutoffFieldsLeaf surface μ F K) :
    Q32CoefficientTubeFieldLeaf surface μ K := by
  obtain ⟨R,A,ε,hR,hA,hε,hBuild⟩ := hFields
  have hL : 0 < R+1 := by positivity
  obtain ⟨S,hS⟩ := q32_coefficientTubeScales_exist surface μ (R+1) ((R+1)*ε)
    hL (mul_pos hL hε)
  refine ⟨R+1,A,hL,hA,S,?_⟩
  intro g H hg hH hh hs ht
  let h2 := bounded_baseCompact_memLp_two surface μ g hg ⟨K,hK,hs⟩
  let a := h2.toLp g
  have ha : (fun z => a z) =ᵐ[μ.liouville] g := h2.coeFn_toLp
  have hah : ∀ᵐ z ∂μ.liouville, ‖a z‖ ≤ H := by
    filter_upwards [ha,hh] with z h1 h2z
    rwa [h1]
  have has : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → a z = 0 := by
    filter_upwards [ha,hs] with z h1 h2z
    rwa [h1]
  have hat : HasLocalTransport surface a 0 :=
    q32_localTransport_ae_congr surface μ ha.symm EventuallyEq.rfl ht
  have hf n := hBuild (S.δ n) (S.pos n) (lt_of_mul_lt_mul_left (hS n) hL.le)
    (S.within_cones n) a H hH hah has hat
  choose Xw Yw P B hWeak hX hY hXa hYa hXs using hf
  exact ⟨{
    limit := a, limit_rep := ha
    w := fun n => q32RadialApproximant surface μ F R (S.δ n) a
    Xw := Xw, Yw := Yw, P := P, B := B
    converge := q32_radialApproximant_converges surface μ F R S a H hH hah
    compact := fun n => q32_radialApproximant_regular_compact surface μ F
      R (S.δ n) hR (S.pos n) a K hK has
    weak_modes := hWeak, modalX := hX, modalY := hY
    Xamp := hXa, Yamp := hYa, Xsupport := hXs }⟩

theorem q32_original_regularity_from_actual_frontier (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (K : Set X) (hK : IsCompact K)
    (hFields : ∀ F : RegularGeodesicFlow surface μ, Q32ActualCutoffFieldsLeaf surface μ F K)
    (hStokes : Q32CoefficientStokesLeaf surface μ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : DirectionBundle surface.regularFlat → ℂ) (H : ℝ),
        MemLp g ∞ μ.liouville → 0 ≤ H →
        (∀ᵐ z ∂μ.liouville, ‖g z‖ ≤ H) →
        (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → g z = 0) →
        HasLocalTransport surface g 0 →
        (∃ P B : ℤ → PhaseL2 surface μ, HasFourierWeakDerivatives surface μ g P B) ∧
        (∀ P B : ℤ → PhaseL2 surface μ, HasFourierWeakDerivatives surface μ g P B →
          UniformCoefficientBound surface μ P B (C*H)) := by
  obtain ⟨F⟩ := q32_construct_regularGeodesicFlow surface μ
  exact q32_original_regularity_from_shell_leaf surface μ K hK
    (q32_shellSequence_of_tubeFields surface μ K
      (q32_tubeFieldLeaf_of_actualCutoffFields surface μ F K hK (hFields F)) hStokes)

#print axioms q32_tubeFieldLeaf_of_actualCutoffFields
#print axioms q32_original_regularity_from_actual_frontier
end Q32.FlatSurface.FourierParallel

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let old ← mkConstWithFreshMVarLevels
    ``Q32.FlatSurface.FourierParallel.q32_original_coefficient_contract
  let candidate ← mkConstWithFreshMVarLevels
    ``Q32.FlatSurface.FourierParallel.q32_original_regularity_from_actual_frontier
  forallTelescope (← inferType old) fun args _ => do
    let originalResult := mkAppN old args
    forallTelescope (← inferType (mkAppN candidate args)) fun leaves result => do
      unless leaves.size == 2 do throwError "Expected exactly two actual remaining leaves."
      unless (← isDefEq originalResult result) do throwError "Q32 original type mismatch."
      logInfo "The exact original statement follows from fixed-scale derivative fields of the explicit radial approximant and compact-support Stokes."
