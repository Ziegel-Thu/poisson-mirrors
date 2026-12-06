import Q32FiniteModeEnergy
import Q32PositionPairing

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Compact support of the unsmoothed input, and geometric chart buffers
on its closed two-scale neighborhood, including that neighborhood's boundary. -/
def Q32SafeSmoothingCover (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (δ : ℝ) (a : PhaseL2 surface μ) : Prop :=
  ∃ R : Set X, IsCompact R ∧
    (∀ᵐ q ∂μ.liouville, phaseProj surface q ∉ R → a q = 0) ∧
    ∀ p : RegularPart X sing, p.val ∈ Metric.cthickening (2*δ) R →
      ∃ c : AuxFlatChart (RegularPart X sing),
        ∀ q : RegularPart X sing, q.val ∈ Metric.ball p.val (4*δ) → q ∈ c.val.source

def q32TransverseSmooth (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (a : PhaseL2 surface μ) : PhaseL2 surface μ :=
  δ⁻¹ • positionKernelAverage surface μ F (positionDerivativeWeight Complex.I) (-δ) a

/-- The geometric and generator construction at fixed s, prior to any
coefficient estimates. Smooth fields and transverse fields are defined
using the actual normalized kernels, not arbitrary witnesses. -/
structure Q32PreparedScaleCore (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (a E : PhaseL2 surface μ) (K : Set X) (H C s : ℝ) where
  δ : ℕ → ℝ
  raw : ℕ → PhaseL2 surface μ
  speed : ℕ → PhaseL2 surface μ
  δpos : ∀ n, 0 < δ n
  δzero : Tendsto δ atTop (𝓝 0)
  raw_bdd : ∀ n, ‖raw n‖ ≤ ‖a‖
  raw_close : ∀ n, ‖raw n - a‖ ≤ C * Real.sqrt (s + δ n ^ 2)
  raw_support : ∀ n, ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → raw n z = 0
  raw_height : ∀ n, ∀ᵐ z ∂μ.liouville, ‖raw n z‖ ≤ H
  safe : ∀ n, Q32SafeSmoothingCover surface μ (δ n) (raw n)
  smooth_compare : ∀ w : PhaseL2 surface μ, Tendsto
    (fun n => inner ℂ w (positionSmoothing surface μ F (δ n) (raw n) - raw n))
    atTop (𝓝 0)
  smooth_graph : ∀ n, HasDerivAt (fun t : ℝ =>
    koopman surface μ F t (positionSmoothing surface μ F (δ n) (raw n))) (speed n) 0
  speed_zero : Tendsto speed atTop (𝓝 0)
  energy_product : ∀ n, ‖speed n‖ * ‖q32TransverseSmooth surface μ F (δ n) (raw n)‖ ≤ C^2 / s
  pair_zero : Tendsto (fun n => firstLinearPairing surface μ E
    (q32TransverseSmooth surface μ F (δ n) (raw n))) atTop (𝓝 0)

def Q32PrepareScaleCoreLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (a E : PhaseL2 surface μ) (K : Set X) (H : ℝ) : Prop :=
  IsCompact K → 0 ≤ H → FlowInvariant F a →
  (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → a z = 0) →
  (∀ᵐ z ∂μ.liouville, ‖a z‖ ≤ H) →
  (∃ u : PhaseL2 surface μ, HasDerivAt (fun t : ℝ => koopman surface μ F t u) E 0) →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s →
    Nonempty (Q32PreparedScaleCore surface μ F a E K H C s)

/-- Fixed-scale smoothed coefficient calculus on true flat charts:
construct actual derivatives, prove their Stokes balance, and identify
both angular projections of the true derivatives. -/
def Q32FixedScaleModalLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) : Prop :=
  ∀ (δ : ℝ) (a Xh : PhaseL2 surface μ), 0 < δ →
    Q32SafeSmoothingCover surface μ δ a →
    HasDerivAt (fun t : ℝ => koopman surface μ F t (positionSmoothing surface μ F δ a)) Xh 0 →
    ∃ (P B : ℤ → PhaseL2 surface μ),
      HasFourierWeakDerivatives surface μ (positionSmoothing surface μ F δ a) P B ∧
      (∀ j, ‖P j‖ = ‖B j‖) ∧
      (∀ j, angularProjection surface μ (j+1) Xh = P j + B (j+2)) ∧
      (∀ j, angularProjection surface μ (j+1) (q32TransverseSmooth surface μ F δ a) =
        Complex.I • (P j - B (j+2)))

theorem q32_scaleConstruction_of_two_leaves (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (a E : PhaseL2 surface μ) (K : Set X) (H : ℝ) (m : ℤ)
    (hcore : Q32PrepareScaleCoreLeaf surface μ F a E K H)
    (hmodal : Q32FixedScaleModalLeaf surface μ F) :
    Q32ScaleConstructionLeaf surface μ F a E K H m := by
  intro hK hH hinv hsup hh hm he
  obtain ⟨C,hC,hprep⟩ := hcore hK hH hinv hsup hh he
  refine ⟨C,hC,?_⟩
  intro s hs
  obtain ⟨S⟩ := hprep s hs
  choose P B hD hbal hX hY using fun n => hmodal (S.δ n) (S.raw n) (S.speed n)
    (S.δpos n) (S.safe n) (S.smooth_graph n)
  refine ⟨{
    δ := S.δ, raw := S.raw, smooth := fun n => positionSmoothing surface μ F (S.δ n) (S.raw n)
    speed := S.speed, P := P, B' := B
    δzero := S.δzero, raw_bdd := S.raw_bdd, raw_close := S.raw_close
    raw_support := S.raw_support, raw_height := S.raw_height
    smooth_bdd := fun n => (positionSmoothing_norm_le surface μ F _ _).trans (S.raw_bdd n)
    smooth_compare := S.smooth_compare, smooth_graph := S.smooth_graph, speed_zero := S.speed_zero
    weakD := hD, coeff_bdd := ?_, pair_zero := ?_ }⟩
  · intro n j
    have hb := q32_finiteMode_energy_from_projections surface μ (S.speed n) _
      (P n) (B n) (hbal n) (hX n) (hY n) j
    have hnum : C^2 / s = (C / Real.sqrt s)^2 := by rw [div_pow,Real.sq_sqrt hs.le]
    have hsq₁ := (hb.1.trans (S.energy_product n))
    have hsq₂ := (hb.2.trans (S.energy_product n))
    rw [hnum] at hsq₁ hsq₂
    have hr : 0 ≤ C / Real.sqrt s := div_nonneg hC (Real.sqrt_nonneg _)
    exact ⟨(sq_le_sq₀ (norm_nonneg _) hr).1 hsq₁,(sq_le_sq₀ (norm_nonneg _) hr).1 hsq₂⟩
  · have heq (n : ℕ) : firstLinearPairing surface μ E (transverseMode surface μ (P n) (B n) m) =
      firstLinearPairing surface μ E (q32TransverseSmooth surface μ F (S.δ n) (S.raw n)) := by
      have hproj := hY n (m-2)
      rw [show m-2+1 = m-1 by omega,show m-2+2 = m by omega] at hproj
      change inner ℂ (transverseMode surface μ (P n) (B n) m) E = _
      rw [← inner_conj_symm,show transverseMode surface μ (P n) (B n) m = _ from hproj.symm]
      exact (congrArg (starRingEnd ℂ) (angularProjection_pairing_of_mode surface μ (m-1) _ E hm)).trans
        (inner_conj_symm _ _)
    simpa only [heq] using S.pair_zero

#print axioms q32_scaleConstruction_of_two_leaves
end Q32.FlatSurface.FourierParallel
