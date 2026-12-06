import FourierParallelRegularityContract
import Q32LocalizedModeEnergy
import Q32WeakFourierIdentification
import Lean

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Actual cutoff smoothings, prior to extracting any derivatives of the
limit. The annular norm product is uniform only for the localized transverse
field; the full transverse field may grow as the shell shrinks. -/
structure Q32CoefficientApproximation (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    (g : DirectionBundle surface.regularFlat → ℂ) (R : ℝ) where
  limit : PhaseL2 surface μ
  limit_rep : (fun z => limit z) =ᵐ[μ.liouville] g
  w : ℕ → PhaseL2 surface μ
  Xw : ℕ → PhaseL2 surface μ
  Yw : ℕ → PhaseL2 surface μ
  Yloc : ℕ → PhaseL2 surface μ
  P : ℕ → ℤ → PhaseL2 surface μ
  B : ℕ → ℤ → PhaseL2 surface μ
  converge : Tendsto w atTop (𝓝 limit)
  weak_modes : ∀ n, HasFourierWeakDerivatives surface μ (w n) (P n) (B n)
  stokes : ∀ n j, ‖P n j‖ = ‖B n j‖
  modalX : ∀ n j, angularProjection surface μ (j+1) (Xw n) = P n j + B n (j+2)
  modalY : ∀ n j, angularProjection surface μ (j+1) (Yw n) =
    Complex.I • (P n j - B n (j+2))
  local_pair : ∀ n j, (inner ℂ (P n j + B n (j+2)) (P n j - B n (j+2))).re =
    (inner ℂ (angularProjection surface μ (j+1) (Xw n))
      ((-Complex.I) • angularProjection surface μ (j+1) (Yloc n))).re
  annular_budget : ∀ n, ‖Xw n‖ * ‖Yloc n‖ ≤ R^2

def Q32CoefficientApproximationLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (K : Set X) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : DirectionBundle surface.regularFlat → ℂ) (H : ℝ),
    MemLp g ∞ μ.liouville → 0 ≤ H →
    (∀ᵐ z ∂μ.liouville, ‖g z‖ ≤ H) →
    (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → g z = 0) →
    HasLocalTransport surface g 0 →
    Nonempty (Q32CoefficientApproximation surface μ g (C*H))

def Q32WeakModeCongrLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : Prop :=
  ∀ (f g : DirectionBundle surface.regularFlat → ℂ) (P B : ℤ → PhaseL2 surface μ),
    f =ᵐ[μ.liouville] g → HasFourierWeakDerivatives surface μ f P B →
      HasFourierWeakDerivatives surface μ g P B

def Q32WeakModeUniqueLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : Prop :=
  ∀ (g : DirectionBundle surface.regularFlat → ℂ) (P B P' B' : ℤ → PhaseL2 surface μ),
    HasFourierWeakDerivatives surface μ g P B → HasFourierWeakDerivatives surface μ g P' B' →
    P = P' ∧ B = B'

theorem q32_coefficient_regularization_limit (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    (g : DirectionBundle surface.regularFlat → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (A : Q32CoefficientApproximation surface μ g R)
    (hCongr : Q32WeakModeCongrLeaf surface μ) :
    ∃ P B : ℤ → PhaseL2 surface μ, HasFourierWeakDerivatives surface μ g P B ∧
      UniformCoefficientBound surface μ P B R := by
  have hbd (n) (j) : ‖A.P n j‖ ≤ R ∧ ‖A.B n j‖ ≤ R := by
    obtain ⟨h1,h2⟩ := q32_localizedMode_energy_from_projections surface μ
      (A.Xw n) (A.Yw n) (A.Yloc n) (A.P n) (A.B n)
      (A.stokes n) (A.modalX n) (A.modalY n) (A.local_pair n) j
    exact ⟨(sq_le_sq₀ (norm_nonneg _) hR).1 (h1.trans (A.annular_budget n)),
      (sq_le_sq₀ (norm_nonneg _) hR).1 (h2.trans (A.annular_budget n))⟩
  let f (n : ℕ) : ℤ ⊕ ℤ → PhaseL2 surface μ
    | .inl j => A.P n j
    | .inr j => A.B n j
  obtain ⟨k,hk,p,hp⟩ := q32_countable_innerWeak_subseq f (fun _ => R) (by
    rintro n (j | j)
    · exact (hbd n j).1
    · exact (hbd n j).2)
  let P (j : ℤ) := p (.inl j)
  let B (j : ℤ) := p (.inr j)
  have hw : q32InnerWeak (A.w ∘ k) A.limit := by
    intro z
    exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp
      (A.converge.comp hk.tendsto_atTop)
  have hDer := q32_weak_fourier_identification surface μ (A.w ∘ k) (A.P ∘ k) (A.B ∘ k)
    A.limit P B (fun n => A.weak_modes (k n)) hw
    (fun j => hp (.inl j)) (fun j => hp (.inr j))
  refine ⟨P,B,hCongr _ g P B A.limit_rep hDer,?_⟩
  intro j
  exact ⟨q32_innerWeak_norm_bound _ _ (fun _ => R) R hR (hp (.inl j))
    tendsto_const_nhds (Eventually.of_forall fun n => (hbd (k n) j).1),
    q32_innerWeak_norm_bound _ _ (fun _ => R) R hR (hp (.inr j))
    tendsto_const_nhds (Eventually.of_forall fun n => (hbd (k n) j).2)⟩

theorem q32_original_regularity_from_split (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (K : Set X) (_hK : IsCompact K)
    (hApprox : Q32CoefficientApproximationLeaf surface μ K)
    (hCongr : Q32WeakModeCongrLeaf surface μ) (hUnique : Q32WeakModeUniqueLeaf surface μ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : DirectionBundle surface.regularFlat → ℂ) (H : ℝ),
        MemLp g ∞ μ.liouville → 0 ≤ H →
        (∀ᵐ z ∂μ.liouville, ‖g z‖ ≤ H) →
        (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → g z = 0) →
        HasLocalTransport surface g 0 →
        (∃ P B : ℤ → PhaseL2 surface μ, HasFourierWeakDerivatives surface μ g P B) ∧
        (∀ P B : ℤ → PhaseL2 surface μ, HasFourierWeakDerivatives surface μ g P B →
          UniformCoefficientBound surface μ P B (C*H)) := by
  obtain ⟨C,hC,hA⟩ := hApprox
  refine ⟨C,hC,?_⟩
  intro g H hg hH hHeight hSup hTransport
  obtain ⟨A⟩ := hA g H hg hH hHeight hSup hTransport
  obtain ⟨P,B,hDer,hBd⟩ := q32_coefficient_regularization_limit surface μ g _ (mul_nonneg hC hH) A hCongr
  refine ⟨⟨P,B,hDer⟩,?_⟩
  intro P' B' hDer'
  obtain ⟨hP,hB⟩ := hUnique g P' B' P B hDer' hDer
  rwa [hP,hB]

#print axioms q32_coefficient_regularization_limit
#print axioms q32_original_regularity_from_split
end Q32.FlatSurface.FourierParallel

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let old ← mkConstWithFreshMVarLevels
    ``Q32.FlatSurface.FourierParallel.q32_original_coefficient_contract
  let candidate ← mkConstWithFreshMVarLevels
    ``Q32.FlatSurface.FourierParallel.q32_original_regularity_from_split
  let originalType ← inferType old
  forallTelescope originalType fun arguments _ => do
    -- The statement has nine outer parameters up through hK. The remaining
    -- result begins with an existential, not another binder.
    forallTelescope (← inferType (mkAppN candidate arguments)) fun leaves result => do
      unless leaves.size == 3 do throwError "Expected exactly three regularity leaves."
      let originalResult := mkAppN old arguments
      unless (← isDefEq originalResult result) do throwError "Q32 original type mismatch."
      logInfo "The exact original coefficient estimate composes from cutoff regularization, representative transfer, and derivative uniqueness."
