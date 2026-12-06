import AnalysisLocalWeakEnergy
import AnalysisLimitsWeakTestBridge

/-! Complex polarization of the weak compactly supported plane energy identity. -/

open MeasureTheory Set Filter
open scoped ContDiff BigOperators ComplexConjugate ENNReal InnerProductSpace

namespace Q32

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The complex L² pairing of two representatives is genuinely integrable. -/
private theorem integrable_star_mul_of_memLp_two (u v : α → ℂ)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => star (u x) * v x) μ := by
  change Integrable ((star u) * v) μ
  exact hu.star.integrable_mul hv

/-- Passing to L² does not change the integral of the pairing. -/
private theorem integral_star_mul_eq_L2_inner (u v : α → ℂ)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, star (u x) * v x ∂μ) = ⟪hu.toLp u, hv.toLp v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  simp only [hx, hy, RCLike.inner_apply', RCLike.star_def]

/-- The energy of a representative of a linear combination is the squared L² norm. -/
private theorem integral_norm_sq_add_mul_eq_L2 (u v : α → ℂ) (a : ℂ)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, ‖u x + a * v x‖ ^ 2 ∂μ) = ‖hu.toLp u + a • hv.toLp v‖ ^ 2 := by
  have hc : MemLp (u + a • v) 2 μ := hu.add (hv.const_smul a)
  have he : (∫ x, ‖u x + a * v x‖ ^ 2 ∂μ) = ‖hc.toLp (u + a • v)‖ ^ 2 := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (integral_norm_sq_eq_L2_norm_sq (u + a • v) hc)
  rw [he, MemLp.toLp_add hu (hv.const_smul a), MemLp.toLp_const_smul]

/-- Polarization at four complex coefficients also retains true L¹ integrability. -/
private theorem complex_L2_polarization
    (u v U V : α → ℂ)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (hE : ∀ a ∈ ({(1 : ℂ), -1, Complex.I, -Complex.I} : Set ℂ),
      (∫ x, ‖u x + a * v x‖ ^ 2 ∂μ) =
      ∫ x, ‖U x + a * V x‖ ^ 2 ∂μ) :
    Integrable (fun x => star (u x) * v x) μ ∧
    Integrable (fun x => star (U x) * V x) μ ∧
    (∫ x, star (u x) * v x ∂μ) = ∫ x, star (U x) * V x ∂μ := by
  refine ⟨integrable_star_mul_of_memLp_two u v hu hv,
    integrable_star_mul_of_memLp_two U V hU hV, ?_⟩
  have hn (a : ℂ) (ha : a ∈ ({(1 : ℂ), -1, Complex.I, -Complex.I} : Set ℂ)) :
      ‖hu.toLp u + a • hv.toLp v‖ ^ 2 = ‖hU.toLp U + a • hV.toLp V‖ ^ 2 := by
    rw [← integral_norm_sq_add_mul_eq_L2 u v a hu hv,
      ← integral_norm_sq_add_mul_eq_L2 U V a hU hV]
    exact hE a ha
  have hp := hn 1 (by simp)
  have hm := hn (-1) (by simp)
  have hi := hn Complex.I (by simp)
  have hmi := hn (-Complex.I) (by simp)
  simp only [one_smul] at hp
  simp only [neg_smul, one_smul, ← sub_eq_add_neg] at hm hmi
  have hp' := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hp
  have hm' := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hm
  have hi' := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hi
  have hmi' := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hmi
  rw [integral_star_mul_eq_L2_inner u v hu hv,
    integral_star_mul_eq_L2_inner U V hU hV,
    inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
  simp only [RCLike.I, hp', hm', hi', hmi']

private theorem weak_add_const_mul (v : ℂ) (f g fx gx : ℂ → ℂ)
    (hf : HasPlaneWeakDeriv v f fx) (hg : HasPlaneWeakDeriv v g gx) (a : ℂ) :
    HasPlaneWeakDeriv v (fun z => f z + a * g z) (fun z => fx z + a * gx z) := by
  have h := hasPlaneWeakDeriv_finset_combination (Finset.univ : Finset (Fin 2)) v
    ![(1 : ℂ), a] ![f, g] ![fx, gx] (by
      intro i hi
      fin_cases i <;> first | simpa using hf | simpa using hg)
  simpa [Fin.sum_univ_two] using h

private theorem combined_energies
    (f g fx fy gx gy : ℂ → ℂ)
    (hf : MemLp f 2 (volume : Measure ℂ))
    (hg : MemLp g 2 (volume : Measure ℂ))
    (hfx : MemLp fx 2 (volume : Measure ℂ))
    (hfy : MemLp fy 2 (volume : Measure ℂ))
    (hgx : MemLp gx 2 (volume : Measure ℂ))
    (hgy : MemLp gy 2 (volume : Measure ℂ))
    (hfxw : HasPlaneWeakDeriv 1 f fx)
    (hfyw : HasPlaneWeakDeriv Complex.I f fy)
    (hgxw : HasPlaneWeakDeriv 1 g gx)
    (hgyw : HasPlaneWeakDeriv Complex.I g gy)
    (K L : Set ℂ) (hK : IsCompact K) (hL : IsCompact L)
    (hsf : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ K → f z = 0)
    (hsg : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ L → g z = 0) :
    ∀ a : ℂ, (∫ z : ℂ, ‖planeWeakPartial fx fy z + a * planeWeakPartial gx gy z‖ ^ 2) =
      (∫ z : ℂ, ‖planeWeakPartialBar fx fy z + a * planeWeakPartialBar gx gy z‖ ^ 2) := by
  intro a
  have hsupport : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ K ∪ L → f z + a * g z = 0 := by
    filter_upwards [hsf, hsg] with z h₁ h₂ hz
    have hKz : z ∉ K := fun hz' => hz (Set.mem_union_left L hz')
    have hLz : z ∉ L := fun hz' => hz (Set.mem_union_right K hz')
    simp [h₁ hKz, h₂ hLz]
  have h := weak_plane_wirtinger_energy (fun z => f z + a * g z)
    (fun z => fx z + a * gx z) (fun z => fy z + a * gy z)
    (hf.add (hg.const_mul a)) (hfx.add (hgx.const_mul a)) (hfy.add (hgy.const_mul a))
    (weak_add_const_mul 1 f g fx gx hfxw hgxw a)
    (weak_add_const_mul Complex.I f g fy gy hfyw hgyw a) (K ∪ L) (hK.union hL) hsupport
  have hp (z : ℂ) : planeWeakPartial (fun z => fx z + a * gx z)
      (fun z => fy z + a * gy z) z =
      planeWeakPartial fx fy z + a * planeWeakPartial gx gy z := by
    simp only [planeWeakPartial]; ring
  have hb (z : ℂ) : planeWeakPartialBar (fun z => fx z + a * gx z)
      (fun z => fy z + a * gy z) z =
      planeWeakPartialBar fx fy z + a * planeWeakPartialBar gx gy z := by
    simp only [planeWeakPartialBar]; ring
  simpa only [hp, hb] using h.1.trans h.2.symm

/-- The two weak Wirtinger pairings are integrable and agree as complex integrals.
The sources need only be L², with weak Cartesian derivatives and almost-everywhere
compact support. -/
theorem weak_plane_wirtinger_bilinear
    (f g fx fy gx gy : ℂ → ℂ)
    (hf : MemLp f 2 (volume : Measure ℂ))
    (hg : MemLp g 2 (volume : Measure ℂ))
    (hfx : MemLp fx 2 (volume : Measure ℂ))
    (hfy : MemLp fy 2 (volume : Measure ℂ))
    (hgx : MemLp gx 2 (volume : Measure ℂ))
    (hgy : MemLp gy 2 (volume : Measure ℂ))
    (hfxw : HasPlaneWeakDeriv 1 f fx)
    (hfyw : HasPlaneWeakDeriv Complex.I f fy)
    (hgxw : HasPlaneWeakDeriv 1 g gx)
    (hgyw : HasPlaneWeakDeriv Complex.I g gy)
    (K L : Set ℂ) (hK : IsCompact K) (hL : IsCompact L)
    (hsf : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ K → f z = 0)
    (hsg : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ L → g z = 0) :
    Integrable (fun z : ℂ => star (planeWeakPartial fx fy z) * planeWeakPartial gx gy z) volume ∧
    Integrable (fun z : ℂ => star (planeWeakPartialBar fx fy z) * planeWeakPartialBar gx gy z) volume ∧
    (∫ z : ℂ, star (planeWeakPartial fx fy z) * planeWeakPartial gx gy z) =
      ∫ z : ℂ, star (planeWeakPartialBar fx fy z) * planeWeakPartialBar gx gy z := by
  have hp := memLp_planeWeakPartial fx fy hfx hfy
  have hq := memLp_planeWeakPartial gx gy hgx hgy
  constructor
  · change Integrable ((star (planeWeakPartial fx fy)) * planeWeakPartial gx gy) volume
    exact hp.1.star.integrable_mul hq.1
  constructor
  · change Integrable ((star (planeWeakPartialBar fx fy)) * planeWeakPartialBar gx gy) volume
    exact hp.2.star.integrable_mul hq.2
  · exact (complex_L2_polarization _ _ _ _ hp.1 hq.1 hp.2 hq.2
      (fun a _ => combined_energies f g fx fy gx gy hf hg hfx hfy hgx hgy
        hfxw hfyw hgxw hgyw K L hK hL hsf hsg a)).2.2

end Q32

#print axioms Q32.weak_plane_wirtinger_bilinear
