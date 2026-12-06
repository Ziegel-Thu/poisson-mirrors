import Q32AuxDiskPositionIntegral
import Q32BochnerLpFubini
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace BigOperators
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

def angularPullback (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (θ : Direction) : PhaseL2 surface μ →ₗᵢ[ℂ] PhaseL2 surface μ :=
  letI : ProperSpace X := surface.proper
  Lp.compMeasurePreservingₗᵢ ℂ (fiberRotate surface.regularFlat θ)
    (fiberRotate_measurePreserving surface.regularFlat μ θ)

theorem angularPullback_continuous (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (a : PhaseL2 surface μ) :
    Continuous (fun θ => angularPullback surface μ θ a) := by
  apply continuous_coinduced_dom.mpr
  letI : ProperSpace X := surface.proper
  letI := regularPhase_secondCountable surface
  letI := regularPhase_sigmaFinite surface μ
  let R (β : ℝ) := fiberRotate surface.regularFlat (β : Direction)
  have hR (β : ℝ) := fiberRotate_measurePreserving surface.regularFlat μ (β : Direction)
  have hmeas : Measurable (Function.uncurry R) :=
    ((fiberRotate_jointContinuous surface.regularFlat).comp
      ((Real.Angle.continuous_coe.comp continuous_fst).prodMk continuous_snd)).measurable
  have hz : ∀ q, R 0 q = q := by intro q; simp [R]
  have hadd (s t : ℝ) (q : RegularPhase surface) : R (s+t) q = R s (R t q) := by
    simp only [R, Real.Angle.coe_add, fiberRotate_add]
  exact continuous_lp_pullback_real_action μ.liouville R hR hmeas hz hadd a

def angularProjection (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (j : ℤ) (a : PhaseL2 surface μ) : PhaseL2 surface μ :=
  ∫ θ : Direction, fourier (-j) θ • angularPullback surface μ θ a ∂angleHaar

theorem angularProjection_integrable (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (j : ℤ) (a : PhaseL2 surface μ) :
    Integrable (fun θ : Direction => fourier (-j) θ • angularPullback surface μ θ a)
      angleHaar := by
  apply (integrable_const ‖a‖).mono'
    (((fourier (-j)).continuous.smul (angularPullback_continuous surface μ a)).aestronglyMeasurable)
  apply Eventually.of_forall
  intro θ
  change ‖fourier (-j) θ • angularPullback surface μ θ a‖ ≤ ‖a‖
  rw [norm_smul, LinearIsometry.norm_map, fourier_apply, Circle.norm_coe, one_mul]

theorem angularProjection_norm_le (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (j : ℤ) (a : PhaseL2 surface μ) :
    ‖angularProjection surface μ j a‖ ≤ ‖a‖ := by
  unfold angularProjection
  apply (norm_integral_le_integral_norm _).trans_eq
  simp only [norm_smul, LinearIsometry.norm_map, fourier_apply, Circle.norm_coe, one_mul,
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

theorem angularProjection_coe_ae (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (j : ℤ) (a : PhaseL2 surface μ) :
    (fun q => angularProjection surface μ j a q) =ᵐ[μ.liouville]
      (fun q => ∫ θ : Direction, fourier (-j) θ • a (fiberRotate surface.regularFlat θ q) ∂angleHaar) := by
  letI : ProperSpace X := surface.proper
  letI := regularPhase_sigmaFinite surface μ
  letI := regularPhase_secondCountable surface
  letI : SecondCountableTopology Direction := by
    unfold Direction Real.Angle AddCircle
    exact QuotientAddGroup.instSecondCountableTopology (AddSubgroup.zmultiples (2 * Real.pi))
  refine bochner_l2_ae_pointwise _ (angularProjection_integrable surface μ j a)
    (fun p : Direction × RegularPhase surface =>
      fourier (-j) p.1 • a (fiberRotate surface.regularFlat p.1 p.2)) ?_ ?_
  · exact (((fourier (-j)).continuous.measurable.comp measurable_fst).smul
      ((Lp.stronglyMeasurable a).measurable.comp
        (fiberRotate_jointContinuous surface.regularFlat).measurable))
  · intro θ
    filter_upwards [Lp.coeFn_smul (fourier (-j) θ) (angularPullback surface μ θ a),
      Lp.coeFn_compMeasurePreserving a (fiberRotate_measurePreserving surface.regularFlat μ θ)]
      with q hq hr
    change (fourier (-j) θ • angularPullback surface μ θ a) q = _
    rw [hq, Pi.smul_apply]
    exact congrArg (fourier (-j) θ • ·) hr

private theorem fourier_angle_add (j : ℤ) (x y : AddCircle (2 * Real.pi)) :
    fourier j (x+y) = fourier j x * fourier j y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

private theorem angular_translate_coeff (f : Direction → ℂ) (j : ℤ) (θ : Direction) :
    (∫ β : Direction, fourier (-j) β • f (θ+β) ∂angleHaar) =
      fourier j θ * fourierCoeff f j := by
  let H (x : Direction) : ℂ := fourier (-j) x • f x
  have hj : fourier j θ * fourier (-j) θ = 1 := by
    rw [← fourier_add, add_neg_cancel]
    exact fourier_zero
  have hcomp (β : Direction) : fourier (-j) β • f (θ+β) =
      fourier j θ • H (β+θ) := by
    rw [show θ+β = β+θ by abel]
    change _ = fourier j θ • (fourier (-j) (β+θ) • f (β+θ))
    have hF : fourier (-j) (β+θ) = fourier (-j) β * fourier (-j) θ :=
      fourier_angle_add (-j) β θ
    rw [hF, smul_smul, show fourier j θ * (fourier (-j) β * fourier (-j) θ) =
      fourier (-j) β by rw [mul_left_comm,hj, mul_one]]
  simp_rw [hcomp]
  rw [integral_smul]
  have hshift : MeasurePreserving (fun β : Direction => β + θ) angleHaar angleHaar := by
    change MeasurePreserving (fun β : AddCircle (2*Real.pi) => β + (show AddCircle (2*Real.pi) from θ))
      AddCircle.haarAddCircle AddCircle.haarAddCircle
    exact measurePreserving_add_right _ _
  rw [hshift.integral_comp (Homeomorph.addRight θ).toMeasurableEquiv.measurableEmbedding]
  rfl

theorem angularProjection_at_chart_ae (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (j : ℤ) (a : PhaseL2 surface μ)
    (e : DirectionChart (RegularPart X sing)) :
    ∀ᵐ q ∂μ.liouville, ∀ hq : directionProj surface.regularFlat q ∈ e.val.source,
      let w := directionLocalEquiv surface.regularFlat e ⟨q,hq⟩
      angularProjection surface μ j a q =
        fourier j w.2 * chartCoeff surface.regularFlat a e j (e.val w.1.val) := by
  filter_upwards [angularProjection_coe_ae surface μ j a] with q hq
  intro hp
  let w := directionLocalEquiv surface.regularFlat e ⟨q,hp⟩
  have hrep : directionMk surface.regularFlat e w.1.val w.1.property w.2 = q :=
    congrArg Subtype.val ((directionLocalEquiv surface.regularFlat e).symm_apply_apply ⟨q,hp⟩)
  let f (θ : Direction) := chartPull surface.regularFlat a e (e.val w.1.val,θ)
  change angularProjection surface μ j a q = fourier j w.2 * fourierCoeff f j
  rw [hq, ← angular_translate_coeff f j w.2]
  apply integral_congr_ae
  exact Eventually.of_forall fun β => by
    change fourier (-j) β • a (fiberRotate surface.regularFlat β q) = _
    rw [← hrep,fiberRotate_mk]
    change _ = fourier (-j) β • chartPull surface.regularFlat a e (e.val w.1.val,w.2+β)
    simp only [chartPull, e.val.map_source w.1.property, dite_true, e.val.left_inv w.1.property]

theorem angularProjection_eigen (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (j : ℤ) (a : PhaseL2 surface μ) (γ : Direction) :
    angularPullback surface μ γ (angularProjection surface μ j a) =
      fourier j γ • angularProjection surface μ j a := by
  letI : ProperSpace X := surface.proper
  let hp := fiberRotate_measurePreserving surface.regularFlat μ γ
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (angularProjection surface μ j a) hp,
    hp.quasiMeasurePreserving.ae_eq_comp (angularProjection_coe_ae surface μ j a),
    Lp.coeFn_smul (fourier j γ) (angularProjection surface μ j a),
    angularProjection_coe_ae surface μ j a] with q hq hrot hsc hproj
  change angularPullback surface μ γ (angularProjection surface μ j a) q =
    angularProjection surface μ j a (fiberRotate surface.regularFlat γ q) at hq
  change angularProjection surface μ j a (fiberRotate surface.regularFlat γ q) =
    (∫ θ : Direction, fourier (-j) θ • a
      (fiberRotate surface.regularFlat θ (fiberRotate surface.regularFlat γ q)) ∂angleHaar) at hrot
  rw [hq,hrot,hsc,Pi.smul_apply,hproj]
  simp only [← fiberRotate_add]
  let f (θ : Direction) : ℂ := a (fiberRotate surface.regularFlat θ q)
  have eq : (∫ θ : Direction, fourier (-j) θ • f (θ + γ) ∂angleHaar) =
      fourier j γ * fourierCoeff f j := by
    simpa only [add_comm] using angular_translate_coeff f j γ
  exact eq

def AngularMode (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (j : ℤ) (a : PhaseL2 surface μ) : Prop :=
  ∀ θ : Direction, angularPullback surface μ θ a = fourier j θ • a

theorem angularMode_orthogonal (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (j k : ℤ) (hjk : j ≠ k) (a b : PhaseL2 surface μ)
    (ha : AngularMode surface μ j a) (hb : AngularMode surface μ k b) :
    inner ℂ a b = 0 := by
  have hFourier := (orthonormal_iff_ite.mp (@orthonormal_fourier (2*Real.pi) _)) j k
  rw [if_neg hjk, ContinuousMap.inner_toLp] at hFourier
  have hpoint (θ : Direction) :
      inner ℂ a b = (star (fourier j θ) * fourier k θ) * inner ℂ a b := by
    have hi := (angularPullback surface μ θ).inner_map_map a b
    rw [ha θ,hb θ,inner_smul_left,inner_smul_right,← mul_assoc] at hi
    exact hi.symm
  calc
    inner ℂ a b = ∫ _ : Direction, inner ℂ a b ∂angleHaar := by
      rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    _ = ∫ θ : Direction, (star (fourier j θ) * fourier k θ) * inner ℂ a b ∂angleHaar :=
      integral_congr_ae (Eventually.of_forall hpoint)
    _ = 0 := by
      rw [integral_mul_const]
      change (∫ θ : AddCircle (2*Real.pi), star (fourier j θ) * fourier k θ
        ∂AddCircle.haarAddCircle) * inner ℂ a b = 0
      have hi : (∫ θ : AddCircle (2*Real.pi), star (fourier j θ) * fourier k θ
        ∂AddCircle.haarAddCircle) = 0 :=
        (integral_congr_ae (Eventually.of_forall (fun θ => mul_comm
          (star (fourier j θ)) (fourier k θ)))).trans hFourier
      rw [hi,zero_mul]

private theorem angularPullback_inv (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (θ : Direction) (a : PhaseL2 surface μ) :
    angularPullback surface μ θ (angularPullback surface μ (-θ) a) = a := by
  letI : ProperSpace X := surface.proper
  let h := surface.regularFlat
  let hp := fiberRotate_measurePreserving h μ θ
  let hm := fiberRotate_measurePreserving h μ (-θ)
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (angularPullback surface μ (-θ) a) hp,
    hp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving a hm)] with q hq hr
  change angularPullback surface μ θ (angularPullback surface μ (-θ) a) q =
    angularPullback surface μ (-θ) a (fiberRotate h θ q) at hq
  change angularPullback surface μ (-θ) a (fiberRotate h θ q) =
    a (fiberRotate h (-θ) (fiberRotate h θ q)) at hr
  rw [hq,hr,← fiberRotate_add,neg_add_cancel,fiberRotate_zero]

theorem angularProjection_pairing_of_mode (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (j : ℤ) (a b : PhaseL2 surface μ)
    (hb : AngularMode surface μ j b) :
    inner ℂ b (angularProjection surface μ j a) = inner ℂ b a := by
  unfold angularProjection
  rw [← integral_inner (𝕜 := ℂ) (angularProjection_integrable surface μ j a) b]
  have hpoint (θ : Direction) :
      inner ℂ b (fourier (-j) θ • angularPullback surface μ θ a) = inner ℂ b a := by
    have hi := (angularPullback surface μ θ).inner_map_map
      (angularPullback surface μ (-θ) b) a
    rw [angularPullback_inv, hb (-θ), inner_smul_left] at hi
    rw [inner_smul_right, hi, ← mul_assoc]
    have hf₁ : fourier j (-θ) = fourier (-j) θ := by
      change fourier j (-(show AddCircle (2*Real.pi) from θ)) = fourier (-j) θ
      simp only [fourier_apply, zsmul_neg, neg_smul]
    rw [hf₁, ← fourier_neg, ← fourier_add, add_neg_cancel, fourier_zero,one_mul]
  have hconst : ∫ _ : Direction, inner ℂ b a ∂angleHaar = inner ℂ b a := by
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  exact (integral_congr_ae (Eventually.of_forall hpoint)).trans hconst

/-- Bessel estimate for the actual fiber Fourier projections on phase L². -/
theorem angularProjection_bessel (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (a : PhaseL2 surface μ) (I : Finset ℤ) :
    (∑ j ∈ I, ‖angularProjection surface μ j a‖ ^ 2) ≤ ‖a‖ ^ 2 := by
  let p := fun j => angularProjection surface μ j a
  let A := ∑ j ∈ I, p j
  have hortho (x y : ℤ) (hne : x ≠ y) : inner ℂ (p x) (p y) = 0 :=
    angularMode_orthogonal surface μ x y hne _ _
      (angularProjection_eigen surface μ x a) (angularProjection_eigen surface μ y a)
  have hpair (j : ℤ) : inner ℂ (p j) a = inner ℂ (p j) (p j) :=
    (angularProjection_pairing_of_mode surface μ j a (p j)
      (angularProjection_eigen surface μ j a)).symm
  have hn (j : ℤ) (hj : j ∈ I) : inner ℂ (p j) A = inner ℂ (p j) (p j) := by
    dsimp [A]
    rw [inner_sum]
    exact Finset.sum_eq_single_of_mem j hj (fun i hi hij => hortho j i hij.symm)
  have hAA : inner ℂ A A = ∑ j ∈ I, inner ℂ (p j) (p j) := by
    conv_lhs => arg 2; change ∑ j ∈ I, p j
    rw [sum_inner]
    exact Finset.sum_congr rfl hn
  have hAa : inner ℂ A a = inner ℂ A A := by
    rw [hAA]
    change inner ℂ (∑ j ∈ I, p j) a = _
    rw [sum_inner]
    exact Finset.sum_congr rfl (fun j _ => hpair j)
  have hsq : ‖A‖ ^ 2 = ∑ j ∈ I, ‖p j‖ ^ 2 := by
    have h := congrArg Complex.re hAA
    have hre (x : PhaseL2 surface μ) : (inner ℂ x x).re = ‖x‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) x
    simpa only [Complex.re_sum,hre] using h
  have hA : ‖A‖ ≤ ‖a‖ := by
    by_cases hz : ‖A‖ = 0
    · exact hz.symm ▸ norm_nonneg a
    have hh := norm_inner_le_norm A a (𝕜 := ℂ)
    rw [hAa, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg A)] at hh
    by_contra! h
    have hp : 0 < ‖A‖ := (norm_nonneg A).lt_of_ne (Ne.symm hz)
    nlinarith [mul_pos hp (sub_pos.mpr h)]
  rw [← hsq]
  exact pow_le_pow_left₀ (norm_nonneg _) hA _

def angularModeSubmodule (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (j : ℤ) : Submodule ℂ (PhaseL2 surface μ) where
  carrier := {a | AngularMode surface μ j a}
  zero_mem' := by intro γ; simp
  add_mem' := by
    intro a b ha hb γ
    rw [map_add,ha γ,hb γ,smul_add]
  smul_mem' := by
    intro c a ha γ
    change angularPullback surface μ γ (c • a) = fourier j γ • (c • a)
    rw [map_smul,ha γ,smul_comm]

/-- The one-ended parity tail, or any injectively enumerated subfamily of
angular modes, converges strongly as a genuine L² sum. -/
theorem angularProjection_summable_injective {ι : Type*}
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (a : PhaseL2 surface μ) (φ : ι → ℤ) (hφ : Function.Injective φ) :
    Summable (fun i => angularProjection surface μ (φ i) a) := by
  let V (i : ι) := angularModeSubmodule surface μ (φ i)
  let v (i : ι) : V i := ⟨angularProjection surface μ (φ i) a,
    angularProjection_eigen surface μ (φ i) a⟩
  have ho : OrthogonalFamily ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ) :=
    fun i j hij x y => angularMode_orthogonal surface μ (φ i) (φ j)
      (fun he => hij (hφ he)) x.val y.val x.property y.property
  have hs : Summable (fun j : ℤ => ‖angularProjection surface μ j a‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) (angularProjection_bessel surface μ a)
  exact (ho.summable_iff_norm_sq_summable v).mpr (hs.comp_injective hφ)

/-- A uniformly bounded moving angular endpoint escapes weakly.
This is the endpoint control needed by a genuine one-ended parity tail. -/
theorem angularMode_escape_weakly (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (j : ℕ → ℤ) (hj : Function.Injective j)
    (b : ℕ → PhaseL2 surface μ) (C : ℝ) (hb : ∀ n, ‖b n‖ ≤ C)
    (hm : ∀ n, AngularMode surface μ (j n) (b n)) (a : PhaseL2 surface μ) :
    Tendsto (fun n => inner ℂ a (b n)) atTop (𝓝 0) := by
  let p (n : ℕ) := angularProjection surface μ (j n) a
  have ht := (angularProjection_summable_injective surface μ a j hj).tendsto_atTop_zero
  have hB : Tendsto (fun n => ‖p n‖ * C) atTop (𝓝 0) := by
    simpa only [norm_zero,zero_mul] using ht.norm.mul (tendsto_const_nhds (x := C))
  refine squeeze_zero_norm (a := fun n => ‖p n‖ * C) (fun n => ?_) hB
  have hh : inner ℂ a (b n) = inner ℂ (p n) (b n) := by
    have h := (angularProjection_pairing_of_mode surface μ (j n) a (b n) (hm n)).symm
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) h
  rw [hh]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))

#print axioms angularMode_escape_weakly
#print axioms angularProjection_summable_injective
#print axioms angularProjection_bessel
#print axioms angularProjection_pairing_of_mode
#print axioms angularMode_orthogonal
#print axioms angularProjection_eigen
#print axioms angularProjection_at_chart_ae
#print axioms angularProjection_coe_ae
#print axioms angularProjection_norm_le
end Q32.FlatSurface.FourierParallel
