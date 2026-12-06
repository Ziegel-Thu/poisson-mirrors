import Q32CoefficientShellFrontier
import AnalysisLimitsCutoff
import FourierParallelClearance

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- A valid upper bound for the support of the derivatives of a radial
cutoff that is constant outside clearance L δ. The cone-free case does
not use infDist to the empty set. -/
def q32CoefficientTube (sing : Finset X) (L δ : ℝ) : Set X :=
  if sing.Nonempty then {x | Metric.infDist x (↑sing : Set X) ≤ L*δ} else ∅

structure Q32CoefficientTubeScales (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (L : ℝ) where
  δ : ℕ → ℝ
  pos : ∀ n, 0 < δ n
  tendsto_zero : Tendsto δ atTop (𝓝 0)
  within_cones : ∀ n (p : {x : X // x ∈ sing}), L*δ n < (surface.cone p).radius
  D : ℝ
  D_nonneg : 0 ≤ D
  measurable : ∀ n, MeasurableSet (q32CoefficientTube sing L (δ n))
  mass : ∀ n, μ.liouville (phaseProj surface ⁻¹' q32CoefficientTube sing L (δ n)) ≤
    ENNReal.ofReal (D * (δ n)^2)

/-- Only the analytic construction remains: given adequate shrinking
scales, construct true fields and derivatives; the tube budget and
transverse localization are no longer obligations of this leaf. -/
structure Q32CoefficientTubeFields (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (g : RegularPhase surface → ℂ)
    (H A L : ℝ) (δ : ℕ → ℝ) where
  limit : PhaseL2 surface μ
  limit_rep : (fun z => limit z) =ᵐ[μ.liouville] g
  w : ℕ → PhaseL2 surface μ
  Xw : ℕ → PhaseL2 surface μ
  Yw : ℕ → PhaseL2 surface μ
  P : ℕ → ℤ → PhaseL2 surface μ
  B : ℕ → ℤ → PhaseL2 surface μ
  converge : Tendsto w atTop (𝓝 limit)
  compact : ∀ n, ∃ C : Set (RegularPart X sing), IsCompact C ∧
    ∀ᵐ z ∂μ.liouville, directionProj surface.regularFlat z ∉ C → w n z = 0
  weak_modes : ∀ n, HasFourierWeakDerivatives surface μ (w n) (P n) (B n)
  modalX : ∀ n j, angularProjection surface μ (j+1) (Xw n) = P n j + B n (j+2)
  modalY : ∀ n j, angularProjection surface μ (j+1) (Yw n) =
    Complex.I • (P n j - B n (j+2))
  Xamp : ∀ n, ∀ᵐ z ∂μ.liouville, phaseProj surface z ∈ q32CoefficientTube sing L (δ n) →
    ‖Xw n z‖ ≤ (A*H)/(δ n)
  Yamp : ∀ n, ∀ᵐ z ∂μ.liouville, phaseProj surface z ∈ q32CoefficientTube sing L (δ n) →
    ‖Yw n z‖ ≤ (A*H)/(δ n)
  Xsupport : ∀ n, ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ q32CoefficientTube sing L (δ n) →
    Xw n z = 0

def Q32CoefficientStokesLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : Prop :=
  ∀ (w : PhaseL2 surface μ) (P B : ℤ → PhaseL2 surface μ),
    (∃ C : Set (RegularPart X sing), IsCompact C ∧
      ∀ᵐ z ∂μ.liouville, directionProj surface.regularFlat z ∉ C → w z = 0) →
    HasFourierWeakDerivatives surface μ w P B → ∀ j, ‖P j‖ = ‖B j‖

def Q32CoefficientTubeFieldLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (K : Set X) : Prop :=
  ∃ L A : ℝ, 0 < L ∧ 0 ≤ A ∧ ∃ S : Q32CoefficientTubeScales surface μ L,
    ∀ (g : RegularPhase surface → ℂ) (H : ℝ),
      MemLp g ∞ μ.liouville → 0 ≤ H →
      (∀ᵐ z ∂μ.liouville, ‖g z‖ ≤ H) →
      (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → g z = 0) →
      HasLocalTransport surface g 0 →
      Nonempty (Q32CoefficientTubeFields surface μ g H A L S.δ)

theorem q32_shellSequence_of_tubeFields (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (K : Set X)
    (hField : Q32CoefficientTubeFieldLeaf surface μ K)
    (hStokes : Q32CoefficientStokesLeaf surface μ) :
    Q32CoefficientShellSequenceLeaf surface μ K := by
  letI : ProperSpace X := surface.proper
  obtain ⟨L,A,_,hA,S,hBuild⟩ := hField
  refine ⟨A,S.D,hA,S.D_nonneg,?_⟩
  intro g H hL hH hh hs ht
  obtain ⟨W⟩ := hBuild g H hL hH hh hs ht
  let E n := q32CoefficientTube sing L (S.δ n)
  have hE n : MeasurableSet (phaseProj surface ⁻¹' E n) :=
    (S.measurable n).preimage
      (measurable_subtype_coe.comp (directionProj_measurable surface.regularFlat))
  -- Use the indicator on an arbitrary L² element, not a constant indicator.
  let Y n := Q32.cutoffL2 μ.liouville _ (hE n) (W.Yw n)
  have hY n : ∀ᵐ z ∂μ.liouville, Y n z =
      (phaseProj surface ⁻¹' E n).indicator (W.Yw n) z :=
    Q32.cutoffL2_coeFn μ.liouville _ (hE n) (W.Yw n)
  refine ⟨{
    limit := W.limit, limit_rep := W.limit_rep
    δ := S.δ, δpos := S.pos, E := E, Emeasurable := S.measurable, Emass := S.mass
    w := W.w, Xw := W.Xw, Yw := W.Yw, Yloc := Y, P := W.P, B := W.B
    converge := W.converge, weak_modes := W.weak_modes
    stokes := fun n => hStokes _ _ _ (W.compact n) (W.weak_modes n)
    modalX := W.modalX, modalY := W.modalY, Xamp := W.Xamp, Xsupport := W.Xsupport
    Yamp := ?_, Ysupport := ?_, Yagree := ?_ }⟩
  · intro n
    filter_upwards [hY n,W.Yamp n] with z he ha hz
    rw [he,Set.indicator_of_mem (show z ∈ phaseProj surface ⁻¹' E n from hz)]
    exact ha hz
  · intro n
    filter_upwards [hY n] with z he hz
    rw [he,Set.indicator_of_notMem (show z ∉ phaseProj surface ⁻¹' E n from hz)]
  · intro n
    filter_upwards [hY n] with z he hz
    rw [he,Set.indicator_of_mem (show z ∈ phaseProj surface ⁻¹' E n from hz)]

#print axioms q32_shellSequence_of_tubeFields
end Q32.FlatSurface.FourierParallel
