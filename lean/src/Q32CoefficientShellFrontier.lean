import Q32RegularityRepresentatives
import Q32AnnularNormBudget

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Remaining geometric construction before using the actual energy
estimate. The support set and amplitude hypotheses express the paper's
cone-annulus computation at each individual smoothing scale. -/
structure Q32CoefficientShellSequence (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    (g : DirectionBundle surface.regularFlat → ℂ) (H A D : ℝ) where
  limit : PhaseL2 surface μ
  limit_rep : (fun z => limit z) =ᵐ[μ.liouville] g
  δ : ℕ → ℝ
  δpos : ∀ n, 0 < δ n
  E : ℕ → Set X
  Emeasurable : ∀ n, MeasurableSet (E n)
  Emass : ∀ n, μ.liouville (phaseProj surface ⁻¹' E n) ≤ ENNReal.ofReal (D*(δ n)^2)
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
  Xamp : ∀ n, ∀ᵐ z ∂μ.liouville, phaseProj surface z ∈ E n → ‖Xw n z‖ ≤ (A*H)/(δ n)
  Yamp : ∀ n, ∀ᵐ z ∂μ.liouville, phaseProj surface z ∈ E n → ‖Yloc n z‖ ≤ (A*H)/(δ n)
  Xsupport : ∀ n, ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ E n → Xw n z = 0
  Ysupport : ∀ n, ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ E n → Yloc n z = 0
  Yagree : ∀ n, ∀ᵐ z ∂μ.liouville, phaseProj surface z ∈ E n → Yw n z = Yloc n z

def Q32CoefficientShellSequenceLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (K : Set X) : Prop :=
  ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧
    ∀ (g : DirectionBundle surface.regularFlat → ℂ) (H : ℝ),
    MemLp g ∞ μ.liouville → 0 ≤ H →
    (∀ᵐ z ∂μ.liouville, ‖g z‖ ≤ H) →
    (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → g z = 0) →
    HasLocalTransport surface g 0 →
    Nonempty (Q32CoefficientShellSequence surface μ g H A D)

theorem q32_coefficientApproximation_of_shellSequence (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (K : Set X)
    (h : Q32CoefficientShellSequenceLeaf surface μ K) :
    Q32CoefficientApproximationLeaf surface μ K := by
  letI : ProperSpace X := surface.proper
  obtain ⟨A,D,hA,hD,hBuild⟩ := h
  refine ⟨A*Real.sqrt D,by positivity,?_⟩
  intro g H hL hH hh hs ht
  obtain ⟨W⟩ := hBuild g H hL hH hh hs ht
  refine ⟨{
    limit := W.limit
    limit_rep := W.limit_rep
    w := W.w
    Xw := W.Xw
    Yw := W.Yw
    Yloc := W.Yloc
    P := W.P
    B := W.B
    converge := W.converge
    weak_modes := W.weak_modes
    stokes := W.stokes
    modalX := W.modalX
    modalY := W.modalY
    local_pair := ?_
    annular_budget := ?_ }⟩
  · intro n j
    have hY : (-Complex.I) • angularProjection surface μ (j+1) (W.Yw n) =
        W.P n j - W.B n (j+2) := by
      rw [W.modalY,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
    rw [← W.modalX n j, ← hY]
    exact congrArg Complex.re (q32_projected_pair_restrict_supported_X surface μ (W.E n)
      (W.Emeasurable n) (W.Xw n) (W.Yw n) (W.Yloc n) (W.Xsupport n) (W.Yagree n) (j+1))
  · intro n
    have hm : MeasurableSet (phaseProj surface ⁻¹' W.E n) :=
      (W.Emeasurable n).preimage
        (measurable_subtype_coe.comp (directionProj_measurable surface.regularFlat))
    have h1 := q32_annular_L2_norm μ.liouville _ hm (W.Xw n) (W.δ n) (A*H) D
      (W.δpos n) (mul_nonneg hA hH) hD (W.Emass n) (W.Xamp n) (W.Xsupport n)
    have h2 := q32_annular_L2_norm μ.liouville _ hm (W.Yloc n) (W.δ n) (A*H) D
      (W.δpos n) (mul_nonneg hA hH) hD (W.Emass n) (W.Yamp n) (W.Ysupport n)
    calc
      _ ≤ (A*H*Real.sqrt D)*(A*H*Real.sqrt D) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring

theorem q32_original_regularity_from_shell_leaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (K : Set X) (hK : IsCompact K)
    (hShell : Q32CoefficientShellSequenceLeaf surface μ K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : DirectionBundle surface.regularFlat → ℂ) (H : ℝ),
        MemLp g ∞ μ.liouville → 0 ≤ H →
        (∀ᵐ z ∂μ.liouville, ‖g z‖ ≤ H) →
        (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → g z = 0) →
        HasLocalTransport surface g 0 →
        (∃ P B : ℤ → PhaseL2 surface μ, HasFourierWeakDerivatives surface μ g P B) ∧
        (∀ P B : ℤ → PhaseL2 surface μ, HasFourierWeakDerivatives surface μ g P B →
          UniformCoefficientBound surface μ P B (C*H)) :=
  q32_original_regularity_from_split surface μ K hK
    (q32_coefficientApproximation_of_shellSequence surface μ K hShell)
    (q32_weakMode_ae_congr surface μ) (q32_weakMode_unique surface μ)

#print axioms q32_coefficientApproximation_of_shellSequence
#print axioms q32_original_regularity_from_shell_leaf
end Q32.FlatSurface.FourierParallel
