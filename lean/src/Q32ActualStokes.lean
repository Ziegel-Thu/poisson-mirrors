import Q32StokesChartIntegration
import Q32WeakPureModes

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

private theorem q32_fourier_energy_factor (j : ℤ) (θ : Direction) (a b : ℂ) (c : ℝ) :
    star (fourier j θ * a) * (c • (fourier j θ * a) + fourier j θ * b) =
      star a * (c • a + b) := by
  let d := fourier j θ
  have hd : star d * d = 1 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    have hnorm : ‖d‖ = 1 := by exact Circle.norm_coe _
    simp [hnorm]
  change star (d * a) * _ = _
  rw [star_mul]
  have h : c • (d * a) + d*b = d*(c • a + b) := by rw [Complex.real_smul,Complex.real_smul]; ring
  rw [h]
  calc
    _ = (star d * d) * (star a * (c • a + b)) := by ring
    _ = _ := by rw [hd,one_mul]

private theorem q32_stokes_phase_term_chart
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (w a : PhaseL2 surface μ) (e : DirectionChart (RegularPart X sing)) (j s : ℤ)
    (ha : AngularMode surface μ (j+s) a)
    (ψ : RegularPart X sing → ℝ) (hψ : ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ ψ)
    (hk : tsupport ψ ⊆ e.val.source) (sgn : ℂ) (t : Plane → ℂ)
    (ht : ∀ z (hz : z ∈ e.val.target) (θ : Direction),
      q32_stokesPhaseJet surface.regularFlat ψ hψ sgn
        (directionMk surface.regularFlat e (e.val.symm z) (e.val.map_target hz) θ) =
          fourier s θ * t z)
    (hg : IntegrableOn
      (fun z => star (chartCoeff surface.regularFlat a e (j+s) z) *
        (q32ChartTest e ψ z • chartCoeff surface.regularFlat a e (j+s) z +
          t z * chartCoeff surface.regularFlat w e j z)) e.val.target volume) :
    let G := q32_stokesWeightedTerm surface μ a (angularProjection surface μ j w)
      (fun q => ψ (directionProj surface.regularFlat q))
      (q32_stokesPhaseJet surface.regularFlat ψ hψ sgn)
    Integrable G μ.liouville ∧ (∫ q, G q ∂μ.liouville) =
      ∫ z in e.val.target, star (chartCoeff surface.regularFlat a e (j+s) z) *
        (q32ChartTest e ψ z • chartCoeff surface.regularFlat a e (j+s) z +
          t z * chartCoeff surface.regularFlat w e j z) := by
  let ν := (volume : Measure Plane).restrict e.val.target
  let I := (ν.prod angleHaar)
  let W := angularProjection surface μ j w
  let G := q32_stokesWeightedTerm surface μ a W
      (fun q => ψ (directionProj surface.regularFlat q))
      (q32_stokesPhaseJet surface.regularFlat ψ hψ sgn)
  refine q32_stokes_lift_chart_integral surface μ e G _ ?_ hg ?_
  · intro q hq
    have hs : directionProj surface.regularFlat q ∉ tsupport ψ := fun hh => hq (hk hh)
    have hz := q32_phaseCutoffJet_zero_off_tsupport surface.regularFlat ψ hψ 1 q hs
    have hy := q32_phaseCutoffJet_zero_off_tsupport surface.regularFlat ψ hψ Complex.I q hs
    simp [G,q32_stokesWeightedTerm,q32_stokesPhaseJet,hz,hy,image_eq_zero_of_notMem_tsupport hs]
  · have hw' := q32_angularProjection_chart_actual surface μ e j w (Lp.memLp w)
    rw [Lp.toLp_coeFn w _] at hw'
    have hpa := q32_angularMode_chart_eq surface μ (j+s) a ha e
    have htarget : ∀ᵐ z : Plane × Direction ∂I, z.1 ∈ e.val.target :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae (self_mem_ae_restrict e.val.open_target.measurableSet)
    filter_upwards [hw',hpa,htarget] with z hw₁ ha₁ hz
    let q := directionMk surface.regularFlat e (e.val.symm z.1) (e.val.map_target hz) z.2
    change chartPull surface.regularFlat W e z = _ at hw₁
    simp only [chartPull,hz,dif_pos] at hw₁ ha₁ ⊢
    change W q = _ at hw₁
    change a q = _ at ha₁
    change G q = _
    rw [show G q = q32_stokesWeightedTerm surface μ a W (fun q => ψ (directionProj surface.regularFlat q)) (q32_stokesPhaseJet surface.regularFlat ψ hψ sgn) q from rfl, q32_stokesWeightedTerm, directionProj_mk, hw₁,ha₁,ht z.1 hz z.2]
    simp only [q32ChartTest,hz,if_pos]
    rw [show (fourier s z.2 * t z.1) * (fourier j z.2 * chartCoeff surface.regularFlat w e j z.1) =
      fourier (j+s) z.2 * (t z.1 * chartCoeff surface.regularFlat w e j z.1) from by
        rw [fourier_add]; ring]
    exact q32_fourier_energy_factor (j+s) z.2 _ _ _

theorem q32_stokes_weighted_cover (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : Q32StokesWeightedCoverLeaf surface μ := by
  intro w P B hd C hC hs
  obtain ⟨N,U,ψ,hψ,hK,hW,hPlus,hMinus⟩ := q32_stokes_partition_with_smooth_weights surface C hC
  refine ⟨N,U,?_⟩
  intro i j
  let e := U.chart i
  let φ := q32ChartTest e (ψ i)
  obtain ⟨hφ,hφc,hφs⟩ := q32_chartTest_smooth_compact surface.regularFlat e (ψ i) (hψ i)
    (hK i).1 (hK i).2
  have hh := q32_actual_coefficient_weighted_stokes surface μ w P B hd e j φ hφ hφc hφs
  obtain ⟨hp,hb⟩ := q32_modeType_of_weakDerivatives surface μ w P B hd
  have hpf := q32_stokes_phase_term_chart surface μ w (P j) e j 1 (hp j) (ψ i) (hψ i)
    (hK i).2 (-1) (Q32.strongPartial (fun z => (φ z : ℂ)))
    (fun z hz θ => (q32_stokesPhaseJet_chart_factors surface.regularFlat (ψ i) (hψ i) e z hz θ).1)
    hh.1
  have hbf := q32_stokes_phase_term_chart surface μ w (B j) e j (-1) (by simpa only [sub_eq_add_neg] using hb j)
    (ψ i) (hψ i) (hK i).2 1 (Q32.strongPartialBar (fun z => (φ z : ℂ)))
    (fun z hz θ => (q32_stokesPhaseJet_chart_factors surface.regularFlat (ψ i) (hψ i) e z hz θ).2)
    (by simpa only [← sub_eq_add_neg] using hh.2.1)
  have he :
      (∫ z, q32_stokesWeightedTerm surface μ (P j) (angularProjection surface μ j w)
        (fun q => ψ i (directionProj surface.regularFlat q))
        (q32_stokesPhaseJet surface.regularFlat (ψ i) (hψ i) (-1)) z ∂μ.liouville) =
      ∫ z, q32_stokesWeightedTerm surface μ (B j) (angularProjection surface μ j w)
        (fun q => ψ i (directionProj surface.regularFlat q))
        (q32_stokesPhaseJet surface.regularFlat (ψ i) (hψ i) 1) z ∂μ.liouville :=
    hpf.2.trans (hh.2.2.trans (by simpa only [← sub_eq_add_neg] using hbf.2.symm))
  have hwe : U.weight i = fun q => ψ i (directionProj surface.regularFlat q) := funext (hW i)
  have hpe : U.plus i = q32_stokesPhaseJet surface.regularFlat (ψ i) (hψ i) (-1) := funext (hPlus i)
  have hbe : U.minus i = q32_stokesPhaseJet surface.regularFlat (ψ i) (hψ i) 1 := funext (hMinus i)
  rw [hwe,hpe,hbe]
  exact ⟨hpf.1,hbf.1,he⟩

theorem q32_compact_support_stokes (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : Q32CoefficientStokesLeaf surface μ :=
  q32_stokes_of_weighted_cover surface μ (q32_stokes_weighted_cover surface μ)

#print axioms q32_fourier_energy_factor
#print axioms q32_stokes_phase_term_chart
#print axioms q32_compact_support_stokes
end Q32.FlatSurface.FourierParallel
