import AnalysisLocalPlaneStokes
import AnalysisLocalApproxIdentity
import AnalysisLocalSmoothDerivative
import AnalysisLocalSmoothPairing
import AnalysisLocalWeakDerivative

/-! Weak Wirtinger energy: almost-everywhere compactly supported L² representatives. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology Convolution ENNReal

namespace Q32

noncomputable def planeWeakPartial (gx gy : ℂ → ℂ) (z : ℂ) : ℂ :=
  (gx z - Complex.I * gy z) / 2

noncomputable def planeWeakPartialBar (gx gy : ℂ → ℂ) (z : ℂ) : ℂ :=
  (gx z + Complex.I * gy z) / 2

/-- A.e. support is enough, since convolution is unchanged at every point when the input
representative is replaced almost everywhere by its compactly supported indicator. -/
theorem hasCompactSupport_planeSmooth_of_ae_support (δ : ℝ) (hδ : 0 < δ)
    (f : ℂ → ℂ) (hf : MemLp f 2 (volume : Measure ℂ))
    (K : Set ℂ) (hK : IsCompact K)
    (hsupp : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ K → f z = 0) :
    HasCompactSupport (planeSmooth δ f) := by
  have hind : K.indicator f =ᵐ[(volume : Measure ℂ)] f := by
    filter_upwards [hsupp] with x hx
    by_cases h : x ∈ K
    · simp [h]
    · simp [h, hx h]
  have hsupport : Function.support (K.indicator f) ⊆ K := by
    intro x hx
    by_contra h
    exact hx (Set.indicator_of_notMem h f)
  have hindcompact : HasCompactSupport (K.indicator f) :=
    HasCompactSupport.of_support_subset_isCompact hK hsupport
  have heq : planeSmooth δ (K.indicator f) = planeSmooth δ f := by
    simp only [planeSmooth_eq_planeConvolution, planeConvolution_eq_convolution]
    exact convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (Filter.EventuallyEq.rfl) hind
  rw [← heq]
  exact hasCompactSupport_planeSmooth δ hδ (K.indicator f) hindcompact

/-- Both weak Wirtinger components are genuinely square-integrable. -/
theorem memLp_planeWeakPartial (gx gy : ℂ → ℂ)
    (hx : MemLp gx 2 (volume : Measure ℂ)) (hy : MemLp gy 2 (volume : Measure ℂ)) :
    MemLp (planeWeakPartial gx gy) 2 volume ∧ MemLp (planeWeakPartialBar gx gy) 2 volume := by
  constructor
  · change MemLp (fun z => (gx z - Complex.I * gy z) / 2) 2 volume
    simpa only [Pi.sub_apply, Pi.add_apply, div_eq_mul_inv, mul_comm] using
      ((hx.sub (hy.const_mul Complex.I)).const_mul ((2 : ℂ)⁻¹))
  · change MemLp (fun z => (gx z + Complex.I * gy z) / 2) 2 volume
    simpa only [Pi.sub_apply, Pi.add_apply, div_eq_mul_inv, mul_comm] using
      ((hx.add (hy.const_mul Complex.I)).const_mul ((2 : ℂ)⁻¹))

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}

/-- The integral of the squared norm really is the squared L² norm. -/
theorem integral_norm_sq_eq_L2_norm_sq (u : α → ℂ) (hu : MemLp u 2 μ) :
    (∫ x, ‖u x‖ ^ 2 ∂μ) = ‖hu.toLp u‖ ^ 2 := by
  have hn : 0 ≤ ∫ x, ‖u x‖ ^ 2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg _)
  rw [Lp.norm_toLp, toReal_eLpNorm hu.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hu.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt hn]

/-- Strong L² convergence, for a general filter and with eventual L² membership,
passes to integrals of squared norms. -/
theorem tendsto_integral_norm_sq_of_L2
    (u : ι → α → ℂ) (v : α → ℂ) (hv : MemLp v 2 μ)
    (hu : ∀ᶠ i in l, MemLp (u i) 2 μ)
    (h : Tendsto (fun i => eLpNorm (fun x => u i x - v x) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖u i x‖ ^ 2 ∂μ) l (𝓝 (∫ x, ‖v x‖ ^ 2 ∂μ)) := by
  classical
  let u' : ι → α → ℂ := fun i => if MemLp (u i) 2 μ then u i else 0
  have hu' : ∀ i, MemLp (u' i) 2 μ := by
    intro i
    by_cases hi : MemLp (u i) 2 μ
    · simpa [u', hi] using hi
    · simp [u', hi]
  have heq : ∀ᶠ i in l, u' i = u i := by
    filter_upwards [hu] with i hi
    simp [u', hi]
  have h' : Tendsto (fun i => eLpNorm (u' i - v) 2 μ) l (𝓝 0) := by
    apply h.congr'
    filter_upwards [heq] with i hi
    change eLpNorm (u i - v) 2 μ = eLpNorm (u' i - v) 2 μ
    rw [hi]
  have hlp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u' hu' v hv).mpr h'
  have hsq := hlp.norm.pow 2
  have hs : Tendsto (fun i => ∫ x, ‖u' i x‖ ^ 2 ∂μ) l
      (𝓝 (∫ x, ‖v x‖ ^ 2 ∂μ)) := by
    simpa only [← integral_norm_sq_eq_L2_norm_sq _ hv,
      ← integral_norm_sq_eq_L2_norm_sq _ (hu' _)] using hsq
  apply hs.congr'
  filter_upwards [heq] with i hi
  rw [hi]

/-- Complex constant linear combinations preserve strong L² convergence. -/
theorem tendsto_eLpNorm_complex_linear_combination
    (u v : ι → α → ℂ) (u₀ v₀ : α → ℂ) (a b : ℂ)
    (hu₀ : MemLp u₀ 2 μ) (hv₀ : MemLp v₀ 2 μ)
    (hu : ∀ᶠ i in l, MemLp (u i) 2 μ)
    (hv : ∀ᶠ i in l, MemLp (v i) 2 μ)
    (htu : Tendsto (fun i => eLpNorm (fun x => u i x - u₀ x) 2 μ) l (𝓝 0))
    (htv : Tendsto (fun i => eLpNorm (fun x => v i x - v₀ x) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun x =>
      (a * u i x + b * v i x) - (a * u₀ x + b * v₀ x)) 2 μ) l (𝓝 0) := by
  have ha : Tendsto (fun i => ‖a‖ₑ * eLpNorm (fun x => u i x - u₀ x) 2 μ) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ‖a‖ₑ) htu (Or.inr (by simp))
  have hb : Tendsto (fun i => ‖b‖ₑ * eLpNorm (fun x => v i x - v₀ x) 2 μ) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ‖b‖ₑ) htv (Or.inr (by simp))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using ha.add hb)
  · exact Filter.Eventually.of_forall fun _ => bot_le
  · filter_upwards [hu, hv] with i hui hvi
    have hdu := hui.sub hu₀
    have hdv := hvi.sub hv₀
    have hid : (fun x => (a * u i x + b * v i x) - (a * u₀ x + b * v₀ x)) =
        (a • (fun x => u i x - u₀ x)) + (b • (fun x => v i x - v₀ x)) := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hid]
    calc
      eLpNorm _ 2 μ ≤ eLpNorm (a • (fun x => u i x - u₀ x)) 2 μ +
          eLpNorm (b • (fun x => v i x - v₀ x)) 2 μ :=
        eLpNorm_add_le (hdu.const_smul a).aestronglyMeasurable
          (hdv.const_smul b).aestronglyMeasurable (by norm_num)
      _ ≤ ‖a‖ₑ * eLpNorm (fun x => u i x - u₀ x) 2 μ +
          ‖b‖ₑ * eLpNorm (fun x => v i x - v₀ x) 2 μ :=
        add_le_add eLpNorm_const_smul_le eLpNorm_const_smul_le

/-- A fixed complex linear combination of two L² functions is L². -/
theorem memLp_complex_linear_combination
    (u v : α → ℂ) (a b : ℂ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    MemLp (fun x => a * u x + b * v x) 2 μ :=
  (hu.const_mul a).add (hv.const_mul b)

/-- Joint convergence of the sum of the two squared-norm integrals; all integrals
are finite eventually because the representatives are eventually in L². -/
theorem tendsto_integral_add_norm_sq_of_L2
    (u v : ι → α → ℂ) (u₀ v₀ : α → ℂ)
    (hu₀ : MemLp u₀ 2 μ) (hv₀ : MemLp v₀ 2 μ)
    (hu : ∀ᶠ i in l, MemLp (u i) 2 μ)
    (hv : ∀ᶠ i in l, MemLp (v i) 2 μ)
    (htu : Tendsto (fun i => eLpNorm (fun x => u i x - u₀ x) 2 μ) l (𝓝 0))
    (htv : Tendsto (fun i => eLpNorm (fun x => v i x - v₀ x) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖u i x‖ ^ 2 + ‖v i x‖ ^ 2 ∂μ) l
      (𝓝 (∫ x, ‖u₀ x‖ ^ 2 + ‖v₀ x‖ ^ 2 ∂μ)) := by
  have ht := (tendsto_integral_norm_sq_of_L2 u u₀ hu₀ hu htu).add
    (tendsto_integral_norm_sq_of_L2 v v₀ hv₀ hv htv)
  rw [integral_add (hu₀.integrable_norm_pow (by norm_num))
    (hv₀.integrable_norm_pow (by norm_num))]
  apply ht.congr'
  filter_upwards [hu, hv] with i hui hvi
  exact (integral_add (hui.integrable_norm_pow (by norm_num))
    (hvi.integrable_norm_pow (by norm_num))).symm

/-- Direct interface to the actual 013 plane mollifier, on positive scales. -/
theorem tendsto_planeSmooth_complex_linear_combination_L2
    (u v : ℂ → ℂ) (hu : MemLp u 2 (volume : Measure ℂ)) (hv : MemLp v 2 volume)
    (a b : ℂ) :
    Tendsto (fun δ : ℝ => eLpNorm (fun z =>
      (a * planeSmooth δ u z + b * planeSmooth δ v z) - (a * u z + b * v z)) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_eLpNorm_complex_linear_combination
      (fun δ => planeSmooth δ u) (fun δ => planeSmooth δ v) u v a b hu hv
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact memLp_planeSmooth δ hδ u hu
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact memLp_planeSmooth δ hδ v hv
  · exact tendsto_planeSmooth_L2 u hu
  · exact tendsto_planeSmooth_L2 v hv

/-- In particular, the energy of any complex linear combination of 013
mollifications converges to the energy of the corresponding limit. -/
theorem tendsto_planeSmooth_complex_linear_combination_energy
    (u v : ℂ → ℂ) (hu : MemLp u 2 (volume : Measure ℂ)) (hv : MemLp v 2 volume)
    (a b : ℂ) :
    Tendsto (fun δ : ℝ => ∫ z : ℂ, ‖a * planeSmooth δ u z + b * planeSmooth δ v z‖ ^ 2)
      (𝓝[>] 0) (𝓝 (∫ z : ℂ, ‖a * u z + b * v z‖ ^ 2)) := by
  apply tendsto_integral_norm_sq_of_L2
    (fun δ z => a * planeSmooth δ u z + b * planeSmooth δ v z)
    (fun z => a * u z + b * v z) (memLp_complex_linear_combination u v a b hu hv)
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact memLp_complex_linear_combination _ _ a b
      (memLp_planeSmooth δ hδ u hu) (memLp_planeSmooth δ hδ v hv)
  · exact tendsto_planeSmooth_complex_linear_combination_L2 u v hu hv a b

/-- Joint convergence of the two unmixed gradient energies for 013. -/
theorem tendsto_planeSmooth_energy_sum
    (u v : ℂ → ℂ) (hu : MemLp u 2 (volume : Measure ℂ)) (hv : MemLp v 2 volume) :
    Tendsto (fun δ : ℝ => ∫ z : ℂ, ‖planeSmooth δ u z‖ ^ 2 + ‖planeSmooth δ v z‖ ^ 2)
      (𝓝[>] 0) (𝓝 (∫ z : ℂ, ‖u z‖ ^ 2 + ‖v z‖ ^ 2)) := by
  apply tendsto_integral_add_norm_sq_of_L2 (fun δ => planeSmooth δ u)
    (fun δ => planeSmooth δ v) u v hu hv
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact memLp_planeSmooth δ hδ u hu
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact memLp_planeSmooth δ hδ v hv
  · exact tendsto_planeSmooth_L2 u hu
  · exact tendsto_planeSmooth_L2 v hv

/-- The two planar weak Wirtinger energies are one quarter of the total weak
Cartesian gradient energy. No pointwise support or smoothness is assumed of `f`. -/
theorem weak_plane_wirtinger_energy (f gx gy : ℂ → ℂ)
    (hf : MemLp f 2 (volume : Measure ℂ))
    (hx : MemLp gx 2 (volume : Measure ℂ)) (hy : MemLp gy 2 (volume : Measure ℂ))
    (hwx : HasPlaneWeakDeriv 1 f gx) (hwy : HasPlaneWeakDeriv Complex.I f gy)
    (K : Set ℂ) (hK : IsCompact K)
    (hsupp : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ K → f z = 0) :
    (∫ z : ℂ, ‖planeWeakPartial gx gy z‖ ^ 2) =
      (1 / 4 : ℝ) * (∫ z : ℂ, ‖gx z‖ ^ 2 + ‖gy z‖ ^ 2) ∧
    (∫ z : ℂ, ‖planeWeakPartialBar gx gy z‖ ^ 2) =
      (1 / 4 : ℝ) * (∫ z : ℂ, ‖gx z‖ ^ 2 + ‖gy z‖ ^ 2) := by
  have hscale : ∀ δ : ℝ, 0 < δ →
      (∫ z : ℂ, ‖planeWeakPartial (planeSmooth δ gx) (planeSmooth δ gy) z‖ ^ 2) =
        (1 / 4 : ℝ) * (∫ z : ℂ, ‖planeSmooth δ gx z‖ ^ 2 + ‖planeSmooth δ gy z‖ ^ 2) ∧
      (∫ z : ℂ, ‖planeWeakPartialBar (planeSmooth δ gx) (planeSmooth δ gy) z‖ ^ 2) =
        (1 / 4 : ℝ) * (∫ z : ℂ, ‖planeSmooth δ gx z‖ ^ 2 + ‖planeSmooth δ gy z‖ ^ 2) := by
    intro δ hδ
    have hxder := fderiv_planeSmooth_eq_planeSmooth_weak δ hδ 1 f gx hf hx hwx
    have hyder := fderiv_planeSmooth_eq_planeSmooth_weak δ hδ Complex.I f gy hf hy hwy
    have h := plane_wirtinger_energy_smooth (planeSmooth δ f)
      (contDiff_planeSmooth δ hδ f hf)
      (hasCompactSupport_planeSmooth_of_ae_support δ hδ f hf K hK hsupp)
    simpa only [strongPartial, strongPartialBar, jetPartial, jetPartialBar, functionFlatJet,
      planeWeakPartial, planeWeakPartialBar, hxder, hyder] using h
  have hpform (a b : ℂ) : (a - Complex.I * b) / 2 =
      (1 / 2 : ℂ) * a + (-Complex.I / 2) * b := by ring
  have hbform (a b : ℂ) : (a + Complex.I * b) / 2 =
      (1 / 2 : ℂ) * a + (Complex.I / 2) * b := by ring
  have hlimp : Tendsto (fun δ : ℝ =>
      ∫ z : ℂ, ‖planeWeakPartial (planeSmooth δ gx) (planeSmooth δ gy) z‖ ^ 2)
      (𝓝[>] 0) (𝓝 (∫ z : ℂ, ‖planeWeakPartial gx gy z‖ ^ 2)) := by
    simpa only [planeWeakPartial, hpform] using
      (tendsto_planeSmooth_complex_linear_combination_energy gx gy hx hy
        (1 / 2 : ℂ) (-Complex.I / 2))
  have hlimb : Tendsto (fun δ : ℝ =>
      ∫ z : ℂ, ‖planeWeakPartialBar (planeSmooth δ gx) (planeSmooth δ gy) z‖ ^ 2)
      (𝓝[>] 0) (𝓝 (∫ z : ℂ, ‖planeWeakPartialBar gx gy z‖ ^ 2)) := by
    simpa only [planeWeakPartialBar, hbform] using
      (tendsto_planeSmooth_complex_linear_combination_energy gx gy hx hy
        (1 / 2 : ℂ) (Complex.I / 2))
  have hlimsum := (tendsto_planeSmooth_energy_sum gx gy hx hy).const_mul (1 / 4 : ℝ)
  constructor
  · apply tendsto_nhds_unique hlimp
    apply hlimsum.congr'
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hscale δ hδ).1.symm
  · apply tendsto_nhds_unique hlimb
    apply hlimsum.congr'
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hscale δ hδ).2.symm

end Q32

#print axioms Q32.weak_plane_wirtinger_energy
#print axioms Q32.hasCompactSupport_planeSmooth_of_ae_support
#print axioms Q32.memLp_planeWeakPartial
