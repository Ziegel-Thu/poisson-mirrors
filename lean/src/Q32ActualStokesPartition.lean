import Q32StokesPartitionAssembly
import Q32PhaseCutoffJet
import FourierParallelRecurrenceFourier
import AnalysisLocalWirtinger

noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

def q32_stokesPhaseJet (h : OrientedFlatAtlas (RegularPart X sing))
    (ψ : RegularPart X sing → ℝ) (hψ : ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ ψ)
    (sgn : ℂ) (q : DirectionBundle h) : ℂ :=
  ((q32_phaseCutoffJet h ψ hψ 1 q : ℂ) +
    (sgn * Complex.I) * (q32_phaseCutoffJet h ψ hψ Complex.I q : ℂ))/2

theorem q32_stokesPhaseJet_sum_zero {ι : Type*} [Fintype ι]
    (h : OrientedFlatAtlas (RegularPart X sing)) (ψ : ι → RegularPart X sing → ℝ)
    (hψ : ∀ i, ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ (ψ i))
    (D : Set (RegularPart X sing)) (hD : IsOpen D) (hone : ∀ x ∈ D, ∑ i, ψ i x = 1)
    (sgn : ℂ) (q : DirectionBundle h) (hq : directionProj h q ∈ D) :
    ∑ i, q32_stokesPhaseJet h (ψ i) (hψ i) sgn q = 0 := by
  have h1 := q32_phaseCutoffJet_sum_zero h ψ hψ D hD hone 1 q hq
  have h2 := q32_phaseCutoffJet_sum_zero h ψ hψ D hD hone Complex.I q hq
  simp only [q32_stokesPhaseJet]
  rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,← Complex.ofReal_sum,
    ← Complex.ofReal_sum,h1,h2,Complex.ofReal_zero,mul_zero,add_zero,zero_div]

/-- Actual finite smooth partition and the cancellation of both
phase-lifted cutoff derivatives over the compact carrier. -/
theorem q32_stokes_partition_with_smooth_weights (surface : EuclideanConeSurface X sing)
    (C : Set (RegularPart X sing)) (hC : IsCompact C) :
    ∃ (N : ℕ) (U : Q32StokesPartition surface C N)
      (ψ : Fin N → RegularPart X sing → ℝ)
      (hψ : ∀ i, ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ (ψ i)),
      (∀ i, HasCompactSupport (ψ i) ∧ tsupport (ψ i) ⊆ (U.chart i).val.source) ∧
      (∀ i q, U.weight i q = ψ i (directionProj surface.regularFlat q)) ∧
      (∀ i q, U.plus i q = q32_stokesPhaseJet surface.regularFlat (ψ i) (hψ i) (-1) q) ∧
      (∀ i q, U.minus i q = q32_stokesPhaseJet surface.regularFlat (ψ i) (hψ i) 1 q) := by
  obtain ⟨N,e,ψ,D,hD,hCD,hone,hψ,hK⟩ := q32_compact_chart_partition surface C hC
  let U : Q32StokesPartition surface C N := {
    chart := e
    weight := fun i q => ψ i (directionProj surface.regularFlat q)
    plus := fun i => q32_stokesPhaseJet surface.regularFlat (ψ i) (hψ i) (-1)
    minus := fun i => q32_stokesPhaseJet surface.regularFlat (ψ i) (hψ i) 1
    weight_one := fun q hq => hone _ (hCD hq)
    plus_zero := fun q hq => q32_stokesPhaseJet_sum_zero surface.regularFlat ψ hψ D hD hone (-1) q (hCD hq)
    minus_zero := fun q hq => q32_stokesPhaseJet_sum_zero surface.regularFlat ψ hψ D hD hone 1 q (hCD hq) }
  exact ⟨N,U,ψ,hψ,hK,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem q32_stokesPhaseJet_chart_factors
    (h : OrientedFlatAtlas (RegularPart X sing))
    (ψ : RegularPart X sing → ℝ) (hψ : ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ ψ)
    (e : DirectionChart (RegularPart X sing)) (z : Plane) (hz : z ∈ e.val.target)
    (θ : Direction) :
    let q := directionMk h e (e.val.symm z) (e.val.map_target hz) θ
    let φ := q32ChartTest e ψ
    q32_stokesPhaseJet h ψ hψ (-1) q =
      fourier 1 θ * Q32.strongPartial (fun x : Plane => (φ x : ℂ)) z ∧
    q32_stokesPhaseJet h ψ hψ 1 q =
      fourier (-1) θ * Q32.strongPartialBar (fun x : Plane => (φ x : ℂ)) z := by
  dsimp only
  let φ := q32ChartTest e ψ
  let F (x : Plane) := ψ (e.val.symm x)
  have hF : DifferentiableAt ℝ F z :=
    ((q32_chartCoordinate_smooth h e ψ hψ z hz).contDiffAt
      (e.val.open_target.mem_nhds hz)).differentiableAt (by simp)
  have he : φ =ᶠ[𝓝 z] F := by
    filter_upwards [e.val.open_target.mem_nhds hz] with x hx
    simp [φ,F,q32ChartTest,hx]
  have hder : fderiv ℝ (fun x : Plane => (φ x : ℂ)) z =
      Complex.ofRealCLM.comp (fderiv ℝ F z) := by
    have h0 := Complex.ofRealCLM.hasFDerivAt.comp z hF.hasFDerivAt
    exact (h0.congr_of_eventuallyEq (he.mono fun _ hx => congrArg Complex.ofReal hx)).fderiv
  change fderiv ℝ (fun x : Plane => (q32ChartTest e ψ x : ℂ)) z = _ at hder
  simp only [q32_stokesPhaseJet,q32_phaseCutoffJet_chart,e.val.right_inv hz, mul_one,
    Q32.strongPartial,Q32.strongPartialBar,Q32.jetPartial,Q32.jetPartialBar,Q32.functionFlatJet,
    hder, ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply]
  have hA := q32_phase_wirtinger_jet_algebra (fderiv ℝ F z) (directionVector θ)
  have hplus := hA.1
  have hminus := hA.2
  rw [fourier_neg,Recurrence.fourier_one_directionVector]
  constructor
  · simp only [neg_mul,one_mul] 
    convert hplus using 1 <;> ring
  · simp only [Complex.star_def] at hminus
    convert hminus using 1 <;> ring

#print axioms q32_stokesPhaseJet_chart_factors
#print axioms q32_stokes_partition_with_smooth_weights
end Q32.FlatSurface.FourierParallel
