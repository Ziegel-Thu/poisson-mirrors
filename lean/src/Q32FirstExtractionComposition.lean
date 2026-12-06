import Q32FirstLimitComposition

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

def q32InnerWeak {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x : ℕ → V) (v : V) : Prop :=
  ∀ w : V, Tendsto (fun n => inner ℂ w (x n)) atTop (𝓝 (inner ℂ w v))

theorem q32_innerWeak_norm_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x : ℕ → V) (v : V) (r : ℕ → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hw : q32InnerWeak x v) (hr : Tendsto r atTop (𝓝 R))
    (hb : ∀ᶠ n in atTop, ‖x n‖ ≤ r n) : ‖v‖ ≤ R := by
  by_cases hv : ‖v‖ = 0
  · rwa [hv]
  have hv' : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
  have hl : Tendsto (fun n => (inner ℂ v (x n)).re) atTop
      (𝓝 ((inner ℂ v v).re)) := Complex.continuous_re.continuousAt.tendsto.comp (hw v)
  have hright := (tendsto_const_nhds (x := ‖v‖)).mul hr
  have hcompare : ∀ᶠ n in atTop, (inner ℂ v (x n)).re ≤ ‖v‖ * r n := by
    filter_upwards [hb] with n hn
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
  have hh := le_of_tendsto_of_tendsto hl hright hcompare
  change RCLike.re (inner ℂ v v) ≤ _ at hh
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ), pow_two] at hh
  exact (mul_le_mul_iff_right₀ hv').mp hh

def Q32FirstWeakSubseqLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (a E : PhaseL2 surface μ) (K : Set X) (H : ℝ) (m : ℤ) : Prop :=
  ∀ C s : ℝ, 0 ≤ C → 0 < s → ∀ S : Q32FirstScaleFamily surface μ F a E m K H C s,
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧
    ∃ (g : PhaseL2 surface μ) (P B : ℤ → PhaseL2 surface μ),
      q32InnerWeak (S.smooth ∘ subseq) g ∧
      (∀ j, q32InnerWeak (fun n => S.P (subseq n) j) (P j)) ∧
      (∀ j, q32InnerWeak (fun n => S.B' (subseq n) j) (B j))

/-- The weakly closed support/height sets and the weak distributional
equations are separate from compactness and from the scalar limit. -/
def Q32FirstWeakIdentificationLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (a E : PhaseL2 surface μ) (K : Set X) (H : ℝ) (m : ℤ) : Prop :=
  ∀ C s : ℝ, ∀ S : Q32FirstScaleFamily surface μ F a E m K H C s,
    ∀ (subseq : ℕ → ℕ), StrictMono subseq →
    ∀ (g : PhaseL2 surface μ) (P B : ℤ → PhaseL2 surface μ),
    q32InnerWeak (S.raw ∘ subseq) g → q32InnerWeak (S.smooth ∘ subseq) g →
    (∀ j, q32InnerWeak (fun n => S.P (subseq n) j) (P j)) →
    (∀ j, q32InnerWeak (fun n => S.B' (subseq n) j) (B j)) →
    (∀ᵐ z ∂μ.liouville, ‖g z‖ ≤ H) ∧
    (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → g z = 0) ∧
    HasLocalTransport surface g 0 ∧ HasFourierWeakDerivatives surface μ g P B

theorem q32_firstExtraction_of_two_leaves
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (a E : PhaseL2 surface μ) (K : Set X)
    (H : ℝ) (m : ℤ)
    (hSub : Q32FirstWeakSubseqLeaf surface μ F a E K H m)
    (hIdent : Q32FirstWeakIdentificationLeaf surface μ F a E K H m) :
    Q32FirstExtractionLeaf surface μ F a E K H m := by
  intro C s hC hs S
  obtain ⟨k,hk,g,P,B,hg,hP,hB⟩ := hSub C s hC hs S
  have hk' := hk.tendsto_atTop
  have hraw : q32InnerWeak (S.raw ∘ k) g := by
    intro w
    have ht := (hg w).sub ((S.smooth_compare w).comp hk')
    simpa only [Function.comp_apply, inner_sub_right, sub_sub_cancel, sub_zero] using ht
  obtain ⟨hH,hK,hLoc,hD⟩ := hIdent C s S k hk g P B hraw hg hP hB
  have hδ := S.δzero.comp hk'
  have hr : Tendsto (fun n => C * Real.sqrt (s + S.δ (k n) ^ 2)) atTop
      (𝓝 (C * Real.sqrt s)) := by
    have ht := (tendsto_const_nhds (x := s)).add (hδ.pow 2)
    rw [zero_pow (by decide : 2 ≠ 0),add_zero] at ht
    exact tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp ht)
  have hclose : ‖g - a‖ ≤ C * Real.sqrt s := by
    apply q32_innerWeak_norm_bound (fun n => S.raw (k n) - a) (g-a) _ _
      (mul_nonneg hC (Real.sqrt_nonneg _)) ?_ hr (Eventually.of_forall fun n => S.raw_close (k n))
    intro w
    simpa only [Function.comp_apply,inner_sub_right] using
      (hraw w).sub (tendsto_const_nhds (x := inner ℂ w a))
  have hc : 0 ≤ C / Real.sqrt s := div_nonneg hC (Real.sqrt_nonneg _)
  have hu : UniformCoefficientBound surface μ P B (C / Real.sqrt s) := by
    intro j
    exact ⟨q32_innerWeak_norm_bound _ _ _ _ hc (hP j) tendsto_const_nhds
        (Eventually.of_forall fun n => (S.coeff_bdd (k n) j).1),
      q32_innerWeak_norm_bound _ _ _ _ hc (hB j) tendsto_const_nhds
        (Eventually.of_forall fun n => (S.coeff_bdd (k n) j).2)⟩
  have hphase : q32InnerWeak
      (fun n => transverseMode surface μ (S.P (k n)) (S.B' (k n)) m)
      (transverseMode surface μ P B m) := by
    intro w
    simpa only [transverseMode, inner_smul_right, inner_sub_right] using
      (tendsto_const_nhds (x := Complex.I)).mul ((hP (m-2) w).sub (hB m w))
  have hpair : Tendsto (fun n => firstLinearPairing surface μ E
      (transverseMode surface μ (S.P (k n)) (S.B' (k n)) m)) atTop
      (𝓝 (firstLinearPairing surface μ E (transverseMode surface μ P B m))) := by
    have hh := (hphase E).star
    change Tendsto (fun n => starRingEnd ℂ (inner ℂ E (transverseMode surface μ (S.P (k n)) (S.B' (k n)) m))) atTop
      (𝓝 (starRingEnd ℂ (inner ℂ E (transverseMode surface μ P B m)))) at hh
    simpa only [firstLinearPairing, inner_conj_symm] using hh
  exact ⟨g,P,B,hH,hK,hLoc,hclose,hD,hu,tendsto_nhds_unique hpair (S.pair_zero.comp hk')⟩

#print axioms q32_innerWeak_norm_bound
#print axioms q32_firstExtraction_of_two_leaves
end Q32.FlatSurface.FourierParallel
