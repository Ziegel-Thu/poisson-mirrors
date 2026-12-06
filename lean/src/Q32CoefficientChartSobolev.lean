import ParallelCoefficient
import FourierParallelDefs
import AnalysisLocalWeightedWeakEnergy

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal ContDiff
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

private theorem coefficient_of_pure_chart_field (ν : Measure Plane) [SigmaFinite ν]
    (f : Plane × Direction → ℂ) (a : Plane → ℂ) (j : ℤ)
    (ha : f =ᵐ[ν.prod angleHaar] (fun w => fourier j w.2 * a w.1)) :
    localFourierCoeff f j =ᵐ[ν] a := by
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with z hz
  change (∫ θ : Direction, fourier (-j) θ • f (z,θ) ∂angleHaar) = a z
  calc
    _ = ∫ _ : Direction, a z ∂angleHaar := by
      apply integral_congr_ae
      filter_upwards [hz] with θ hθ
      change f (z,θ) = fourier j θ * a z at hθ
      rw [hθ, smul_eq_mul, ← mul_assoc, ← fourier_add, neg_add_cancel, fourier_zero, one_mul]
    _ = _ := by simp [Measure.real]

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_chart_derivative_memLp_two (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (e : DirectionChart (RegularPart X sing))
    (j : ℤ) (P B : PhaseL2 surface μ) (gx gy : Plane → ℂ)
    (hP : chartPull surface.regularFlat P e =ᵐ[
        ((volume : Measure Plane).restrict e.val.target).prod angleHaar]
      fun w => fourier (j+1) w.2 * ((gx w.1-Complex.I*gy w.1)/2))
    (hB : chartPull surface.regularFlat B e =ᵐ[
        ((volume : Measure Plane).restrict e.val.target).prod angleHaar]
      fun w => fourier (j-1) w.2 * ((gx w.1+Complex.I*gy w.1)/2)) :
    MemLp gx 2 ((volume : Measure Plane).restrict e.val.target) ∧
    MemLp gy 2 ((volume : Measure Plane).restrict e.val.target) := by
  let ν := (volume : Measure Plane).restrict e.val.target
  let p := chartCoeff surface.regularFlat P e (j+1)
  let b := chartCoeff surface.regularFlat B e (j-1)
  have hp : MemLp p 2 ν := chartCoeff_memLp_two surface μ _ (Lp.memLp P) e _
  have hb : MemLp b 2 ν := chartCoeff_memLp_two surface μ _ (Lp.memLp B) e _
  have hpa : p =ᵐ[ν] fun z => (gx z-Complex.I*gy z)/2 :=
    coefficient_of_pure_chart_field ν _ _ _ hP
  have hba : b =ᵐ[ν] fun z => (gx z+Complex.I*gy z)/2 :=
    coefficient_of_pure_chart_field ν _ _ _ hB
  constructor
  · refine (hp.add hb).ae_eq ?_
    filter_upwards [hpa,hba] with z hu hv
    change p z + b z = gx z
    rw [hu,hv]
    ring
  · refine ((hp.sub hb).const_mul Complex.I).ae_eq ?_
    filter_upwards [hpa,hba] with z hu hv
    change Complex.I * (p z - b z) = gy z
    rw [hu,hv]
    calc
      _ = -(Complex.I * Complex.I) * gy z := by ring
      _ = _ := by rw [Complex.I_mul_I,neg_neg,one_mul]

/-- The actual weak coefficient interfaces admit the planar weighted
Stokes test in every chart. The residual global step is cancellation
of the derivatives of a compact smooth partition of unity. -/
theorem q32_actual_coefficient_weighted_stokes (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (w : PhaseL2 surface μ)
    (P B : ℤ → PhaseL2 surface μ)
    (hD : HasFourierWeakDerivatives surface μ w P B)
    (e : DirectionChart (RegularPart X sing)) (j : ℤ)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ e.val.target) :
    let f := chartCoeff surface.regularFlat w e j
    let p := chartCoeff surface.regularFlat (P j) e (j+1)
    let b := chartCoeff surface.regularFlat (B j) e (j-1)
    let L := fun z => star (p z) *
      (φ z • p z + Q32.strongPartial (fun x : Plane => (φ x : ℂ)) z * f z)
    let R := fun z => star (b z) *
      (φ z • b z + Q32.strongPartialBar (fun x : Plane => (φ x : ℂ)) z * f z)
    IntegrableOn L e.val.target volume ∧ IntegrableOn R e.val.target volume ∧
      (∫ z in e.val.target, L z) = ∫ z in e.val.target, R z := by
  obtain ⟨gx,gy,hx,hy,hP,hB⟩ := hD e j
  obtain ⟨hx2,hy2⟩ := q32_chart_derivative_memLp_two surface μ e j _ _ gx gy hP hB
  let ν := (volume : Measure Plane).restrict e.val.target
  let f := chartCoeff surface.regularFlat w e j
  let p := chartCoeff surface.regularFlat (P j) e (j+1)
  let b := chartCoeff surface.regularFlat (B j) e (j-1)
  have hpa : p =ᵐ[ν] Q32.planeWeakPartial gx gy :=
    coefficient_of_pure_chart_field ν _ _ _ hP
  have hba : b =ᵐ[ν] Q32.planeWeakPartialBar gx gy :=
    coefficient_of_pure_chart_field ν _ _ _ hB
  let L (z : Plane) := star (p z) *
    (φ z • p z + Q32.strongPartial (fun x : Plane => (φ x : ℂ)) z * f z)
  let R (z : Plane) := star (b z) *
    (φ z • b z + Q32.strongPartialBar (fun x : Plane => (φ x : ℂ)) z * f z)
  let L' (z : Plane) := star (Q32.planeWeakPartial gx gy z) *
    (φ z • Q32.planeWeakPartial gx gy z + Q32.strongPartial (fun x : Plane => (φ x : ℂ)) z * f z)
  let R' (z : Plane) := star (Q32.planeWeakPartialBar gx gy z) *
    (φ z • Q32.planeWeakPartialBar gx gy z + Q32.strongPartialBar (fun x : Plane => (φ x : ℂ)) z * f z)
  have hL : L =ᵐ[ν] L' := by
    filter_upwards [hpa] with z hz
    simp only [L,L',hz]
  have hR : R =ᵐ[ν] R' := by
    filter_upwards [hba] with z hz
    simp only [R,R',hz]
  have h := Q32.weak_plane_wirtinger_weighted e.val.target f gx gy
    (chartCoeff_memLp_two surface μ _ (Lp.memLp w) e j) hx2 hy2
    ⟨e.val.open_target,hx⟩ ⟨e.val.open_target,hy⟩ φ hφ hφc hφs
  exact ⟨h.1.congr hL.symm,h.2.1.congr hR.symm,
    (integral_congr_ae hL).trans (h.2.2.trans (integral_congr_ae hR.symm))⟩

#print axioms q32_chart_derivative_memLp_two
#print axioms q32_actual_coefficient_weighted_stokes
end Q32.FlatSurface.FourierParallel
