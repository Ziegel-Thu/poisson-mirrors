import Q32Mathlib

/-! General Poisson thinning for an independent Poisson count and iid marks.
The mark law may be arbitrary (including atomic). This is a single-box
construction, not a construction of a stationary planar point process.

Migrated from the three Q6.1 Pathlaw modules listed below. Their proofs and
binders are retained, with generic names and this project namespace. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators NNReal

namespace Q32.PoissonThinning

variable {A : Type*} [MeasurableSpace A]

/- Adapted from Q6.1 src/PathlawPoissonGenerating.lean, lines 10–34. -/
/-- Complex probability-generating function. There is no restriction |z| ≤ 1:
Poisson has every exponential moment. -/
lemma poisson_complexGenerating (r : ℝ≥0) (z : ℂ) :
    (∫ m : ℕ, z ^ m ∂poissonMeasure r) =
      Complex.exp ((r : ℂ) * (z - 1)) := by
  rw [integral_poissonMeasure r]
  simp_rw [Complex.real_smul]
  calc
    (∑' m : ℕ, ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * z ^ m)
        = (Real.exp (-(r : ℝ)) : ℂ) *
          ∑' m : ℕ, (((r : ℂ) * z) ^ m / (m.factorial : ℂ)) := by
            rw [← tsum_mul_left]
            congr 1
            funext m
            push_cast
            rw [mul_pow]
            ring
    _ = (Real.exp (-(r : ℝ)) : ℂ) * Complex.exp ((r : ℂ) * z) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)).tsum_eq,
        Complex.exp_eq_exp_ℂ]
    _ = Complex.exp ((r : ℂ) * (z - 1)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring

/- Adapted from Q6.1 src/PathlawFiniteSampleCharacteristic.lean, lines 10–135. -/
def colorPhase {n : ℕ} (B : Fin n → Set A) (t : Fin n → ℝ) (a : A) : ℂ :=
  Complex.exp (∑ i, if a ∈ B i then (t i : ℂ) * Complex.I else 0)

lemma colorPhase_one_add {n : ℕ} (B : Fin n → Set A) (t : Fin n → ℝ)
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j))) (a : A) :
    colorPhase B t a =
      1 + ∑ i, if a ∈ B i then Complex.exp ((t i : ℂ) * Complex.I) - 1 else 0 := by
  by_cases h : ∃ i, a ∈ B i
  · obtain ⟨i, hi⟩ := h
    have hj (j : Fin n) (hji : j ≠ i) : a ∉ B j :=
      fun hja => Set.disjoint_left.mp (hdis hji.symm) hi hja
    have he : (∑ j, if a ∈ B j then (t j : ℂ) * Complex.I else 0) =
        (t i : ℂ) * Complex.I := by
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        simp [hj j hji]
      · simp
    have hs : (∑ j, if a ∈ B j then Complex.exp ((t j : ℂ) * Complex.I) - 1 else 0) =
        Complex.exp ((t i : ℂ) * Complex.I) - 1 := by
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        simp [hj j hji]
      · simp
    rw [colorPhase, he, hs]
    ring
  · push Not at h
    simp [colorPhase, h]

lemma colorPhase_integral {n : ℕ} (ν : Measure A) [IsProbabilityMeasure ν]
    (B : Fin n → Set A) (t : Fin n → ℝ) (hB : ∀ i, MeasurableSet (B i))
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j))) :
    (∫ a, colorPhase B t a ∂ν) =
      1 + ∑ i, (ν.real (B i) : ℂ) * (Complex.exp ((t i : ℂ) * Complex.I) - 1) := by
  have hi (i : Fin n) : Integrable
      (fun a => if a ∈ B i then Complex.exp ((t i : ℂ) * Complex.I) - 1 else 0) ν := by
    exact (integrable_const _).indicator (hB i)
  have hint (i : Fin n) :
      (∫ a, if a ∈ B i then Complex.exp ((t i : ℂ) * Complex.I) - 1 else 0 ∂ν) =
        (ν.real (B i) : ℂ) * (Complex.exp ((t i : ℂ) * Complex.I) - 1) := by
    change (∫ a, (B i).indicator
      (fun _ : A => Complex.exp ((t i : ℂ) * Complex.I) - 1) a ∂ν) = _
    rw [integral_indicator_const _ (hB i), Complex.real_smul]
  simp_rw [colorPhase_one_add B t hdis]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i)),
    integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_const, probReal_univ, one_smul, hint]

/-- Exact finite-sample joint characteristic expression, on the finite product
space. Restriction of the infinite iid sequence has this same law. -/
lemma finiteSample_phase_product {n m : ℕ} (ν : Measure A)
    [IsProbabilityMeasure ν] (B : Fin n → Set A) (t : Fin n → ℝ)
    (hB : ∀ i, MeasurableSet (B i))
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j))) :
    (∫ u : Fin m → A, ∏ j, colorPhase B t (u j)
      ∂Measure.pi (fun _ : Fin m => ν)) =
      (1 + ∑ i, (ν.real (B i) : ℂ) *
        (Complex.exp ((t i : ℂ) * Complex.I) - 1)) ^ m := by
  rw [integral_fintype_prod_eq_pow]
  simp only [Fintype.card_fin, colorPhase_integral ν B t hB hdis]

def finiteCount {n m : ℕ} (B : Fin n → Set A) (u : Fin m → A)
    (i : Fin n) : ℕ := ∑ j, if u j ∈ B i then 1 else 0

lemma finiteSample_exp_eq_product {n m : ℕ} (B : Fin n → Set A)
    (t : Fin n → ℝ) (u : Fin m → A) :
    Complex.exp (∑ i, (t i : ℂ) * (finiteCount B u i : ℂ) * Complex.I) =
      ∏ j, colorPhase B t (u j) := by
  have hs : (∑ i, (t i : ℂ) * (finiteCount B u i : ℂ) * Complex.I) =
      ∑ j, ∑ i, if u j ∈ B i then (t i : ℂ) * Complex.I else 0 := by
    simp_rw [finiteCount, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp_all
  rw [hs, Complex.exp_sum]
  rfl

lemma finiteSample_characteristic {n m : ℕ} (ν : Measure A)
    [IsProbabilityMeasure ν] (B : Fin n → Set A) (t : Fin n → ℝ)
    (hB : ∀ i, MeasurableSet (B i))
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j))) :
    (∫ u : Fin m → A,
      Complex.exp (∑ i, (t i : ℂ) * (finiteCount B u i : ℂ) * Complex.I)
      ∂Measure.pi (fun _ : Fin m => ν)) =
      (1 + ∑ i, (ν.real (B i) : ℂ) *
        (Complex.exp ((t i : ℂ) * Complex.I) - 1)) ^ m := by
  simp_rw [finiteSample_exp_eq_product]
  exact finiteSample_phase_product ν B t hB hdis

lemma colorPhase_measurable {n : ℕ} (B : Fin n → Set A)
    (t : Fin n → ℝ) (hB : ∀ i, MeasurableSet (B i)) :
    Measurable (colorPhase B t) := by
  apply Complex.continuous_exp.measurable.comp
  exact Finset.measurable_sum _ fun i _ => measurable_const.ite (hB i) measurable_const

lemma finiteSample_prefix_law (ν : Measure A) [IsProbabilityMeasure ν] (m : ℕ) :
    Measure.map (fun u : ℕ → A => fun i : Fin m => u i)
      (Measure.infinitePi (fun _ : ℕ => ν)) = Measure.pi (fun _ : Fin m => ν) := by
  rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν)
    (f := fun i : Fin m => (i : ℕ)) Fin.val_injective,
    Measure.infinitePi_eq_pi]

lemma finiteSample_infinitePrefix_characteristic {n m : ℕ} (ν : Measure A)
    [IsProbabilityMeasure ν] (B : Fin n → Set A) (t : Fin n → ℝ)
    (hB : ∀ i, MeasurableSet (B i))
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j))) :
    (∫ u : ℕ → A,
      Complex.exp (∑ i, (t i : ℂ) *
        (finiteCount B (fun j : Fin m => u j) i : ℂ) * Complex.I)
      ∂Measure.infinitePi (fun _ : ℕ => ν)) =
      (1 + ∑ i, (ν.real (B i) : ℂ) *
        (Complex.exp ((t i : ℂ) * Complex.I) - 1)) ^ m := by
  simp_rw [finiteSample_exp_eq_product]
  have hf : Measurable (fun v : Fin m → A => ∏ j, colorPhase B t (v j)) :=
    Finset.measurable_prod _ fun j _ =>
      (colorPhase_measurable B t hB).comp (measurable_pi_apply j)
  have hp : Measurable (fun u : ℕ → A => fun i : Fin m => u i) := by fun_prop
  have h := integral_map (μ := Measure.infinitePi (fun _ : ℕ => ν))
    hp.aemeasurable hf.aestronglyMeasurable
  rw [finiteSample_prefix_law ν m] at h
  rw [← h]
  exact finiteSample_phase_product ν B t hB hdis

/- Adapted from Q6.1 src/PathlawPoissonSplit.lean, lines 11–161. -/
abbrev PoissonizedSample (A : Type*) := ℕ × (ℕ → A)

def poissonizedLaw (ν : Measure A) (r : ℝ≥0) : Measure (PoissonizedSample A) :=
  (poissonMeasure r).prod (Measure.infinitePi (fun _ : ℕ => ν))

instance poissonizedLaw_probability (ν : Measure A) [IsProbabilityMeasure ν] (r : ℝ≥0) :
    IsProbabilityMeasure (poissonizedLaw ν r) := by
  unfold poissonizedLaw
  infer_instance

def poissonizedCount (B : Set A) (p : PoissonizedSample A) : ℕ :=
  ∑ j : Fin p.1, if p.2 j ∈ B then 1 else 0

lemma poissonizedCount_measurable (B : Set A) (hB : MeasurableSet B) :
    Measurable (poissonizedCount B) := by
  apply measurable_from_prod_countable_right
  intro m
  change Measurable (fun u : ℕ → A => ∑ j : Fin m, if u j ∈ B then (1 : ℕ) else 0)
  exact Finset.measurable_sum _ fun j _ =>
    measurable_const.ite (hB.preimage (measurable_pi_apply (j : ℕ))) measurable_const

def poissonizedPhase {n : ℕ} (B : Fin n → Set A) (t : Fin n → ℝ)
    (p : PoissonizedSample A) : ℂ :=
  Complex.exp (∑ i, (t i : ℂ) * (poissonizedCount (B i) p : ℂ) * Complex.I)

lemma poissonizedPhase_measurable {n : ℕ} (B : Fin n → Set A)
    (t : Fin n → ℝ) (hB : ∀ i, MeasurableSet (B i)) :
    Measurable (poissonizedPhase B t) := by
  apply Complex.continuous_exp.measurable.comp
  apply Finset.measurable_sum
  intro i _
  exact (measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℂ))).comp
    (poissonizedCount_measurable (B i) (hB i)))).mul measurable_const

lemma poissonizedPhase_norm {n : ℕ} (B : Fin n → Set A)
    (t : Fin n → ℝ) (p : PoissonizedSample A) :
    ‖poissonizedPhase B t p‖ = 1 := by
  simp [poissonizedPhase, Complex.norm_exp, Complex.mul_re]

lemma poissonizedPhase_integrable {n : ℕ} (ν : Measure A) [IsProbabilityMeasure ν]
    (r : ℝ≥0) (B : Fin n → Set A) (t : Fin n → ℝ) (hB : ∀ i, MeasurableSet (B i)) :
    Integrable (poissonizedPhase B t) (poissonizedLaw ν r) := by
  apply Integrable.of_bound (poissonizedPhase_measurable B t hB).aestronglyMeasurable 1
  exact ae_of_all _ fun p => (poissonizedPhase_norm B t p).le

lemma poissonized_characteristic {n : ℕ} (ν : Measure A) [IsProbabilityMeasure ν]
    (r : ℝ≥0) (B : Fin n → Set A) (t : Fin n → ℝ)
    (hB : ∀ i, MeasurableSet (B i))
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j))) :
    (∫ p, poissonizedPhase B t p ∂poissonizedLaw ν r) =
      Complex.exp ((r : ℂ) * ∑ i, (ν.real (B i) : ℂ) *
        (Complex.exp ((t i : ℂ) * Complex.I) - 1)) := by
  rw [poissonizedLaw, integral_prod _ (poissonizedPhase_integrable ν r B t hB)]
  have hinner (m : ℕ) :
      (∫ u : ℕ → A, poissonizedPhase B t (m, u)
        ∂Measure.infinitePi (fun _ : ℕ => ν)) =
      (1 + ∑ i, (ν.real (B i) : ℂ) *
        (Complex.exp ((t i : ℂ) * Complex.I) - 1)) ^ m := by
    exact finiteSample_infinitePrefix_characteristic ν B t hB hdis
  simp_rw [hinner]
  rw [poisson_complexGenerating]
  congr 1
  ring

lemma poissonized_real_jointLaw {n : ℕ} (ν : Measure A) [IsProbabilityMeasure ν]
    (r : ℝ≥0) (B : Fin n → Set A) (hB : ∀ i, MeasurableSet (B i))
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j))) :
    Measure.map (fun p : PoissonizedSample A => fun i =>
      (poissonizedCount (B i) p : ℝ)) (poissonizedLaw ν r) =
      Measure.pi (fun i => (poissonMeasure (r * (ν (B i)).toNNReal)).map
        (fun k : ℕ => (k : ℝ))) := by
  have hX : Measurable (fun p : PoissonizedSample A => fun i =>
      (poissonizedCount (B i) p : ℝ)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (poissonizedCount_measurable (B i) (hB i))
  haveI : IsProbabilityMeasure (Measure.map (fun p : PoissonizedSample A =>
      fun i => (poissonizedCount (B i) p : ℝ)) (poissonizedLaw ν r)) :=
    Measure.isProbabilityMeasure_map hX.aemeasurable
  have hLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → WithLp 2 (Fin n → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
  apply charFun_eq_pi_iff.mp
  intro t
  rw [Measure.map_map hLp hX, charFun_apply,
    integral_map (hLp.comp hX).aemeasurable (by fun_prop)]
  have he : (fun p : PoissonizedSample A =>
      Complex.exp (inner ℝ (WithLp.toLp 2 (fun i =>
        (poissonizedCount (B i) p : ℝ))) t * Complex.I)) =
        poissonizedPhase B (fun i => t i) := by
    funext p
    dsimp [poissonizedPhase]
    congr 1
    simp [PiLp.inner_apply, Real.inner_apply, Finset.sum_mul, Finset.mul_sum, mul_comm]
  simp only [Function.comp_apply]
  rw [he, poissonized_characteristic ν r B (fun i => t i) hB hdis,
    Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [charFun_map_cast_poissonMeasure]
  congr 1
  simp [measureReal_def, ENNReal.toReal, mul_assoc]

lemma poissonSplit_jointLaw {n : ℕ} (ν : Measure A) [IsProbabilityMeasure ν]
    (r : ℝ≥0) (B : Fin n → Set A) (hB : ∀ i, MeasurableSet (B i))
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j))) :
    Measure.map (fun p : PoissonizedSample A => fun i =>
      poissonizedCount (B i) p) (poissonizedLaw ν r) =
      Measure.pi (fun i => poissonMeasure (r * (ν (B i)).toNNReal)) := by
  let e : (Fin n → ℕ) → (Fin n → ℝ) := fun v i => (v i : ℝ)
  have he : MeasurableEmbedding e := by
    refine ⟨?_, measurable_of_countable _, ?_⟩
    · intro v w h
      funext i
      exact Nat.cast_injective (congrFun h i)
    · intro s _
      exact ((Set.to_countable s).image e).measurableSet
  apply he.map_injective
  rw [Measure.map_map he.measurable (measurable_pi_iff.mpr
    (fun i => poissonizedCount_measurable (B i) (hB i)))]
  rw [Measure.pi_map_pi (fun i => (measurable_of_countable (fun k : ℕ => (k : ℝ))).aemeasurable)]
  exact poissonized_real_jointLaw ν r B hB hdis

lemma poissonSplit_marginal {n : ℕ} (ν : Measure A) [IsProbabilityMeasure ν]
    (r : ℝ≥0) (B : Fin n → Set A) (hB : ∀ i, MeasurableSet (B i))
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j))) (i : Fin n) :
    Measure.map (poissonizedCount (B i)) (poissonizedLaw ν r) =
      poissonMeasure (r * (ν (B i)).toNNReal) := by
  have h := congrArg (Measure.map (Function.eval i))
    (poissonSplit_jointLaw ν r B hB hdis)
  rw [Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.mpr
    (fun j => poissonizedCount_measurable (B j) (hB j))),
    (measurePreserving_eval (fun j => poissonMeasure (r * (ν (B j)).toNNReal)) i).map_eq] at h
  exact h

lemma poissonSplit_iIndepFun {n : ℕ} (ν : Measure A) [IsProbabilityMeasure ν]
    (r : ℝ≥0) (B : Fin n → Set A) (hB : ∀ i, MeasurableSet (B i))
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j))) :
    iIndepFun (fun i => poissonizedCount (B i)) (poissonizedLaw ν r) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (poissonizedCount_measurable (B i) (hB i)).aemeasurable)).mpr
  simp_rw [poissonSplit_marginal ν r B hB hdis]
  exact poissonSplit_jointLaw ν r B hB hdis

lemma poissonSplit_countLaw (ν : Measure A) [IsProbabilityMeasure ν]
    (r : ℝ≥0) (B : Set A) (hB : MeasurableSet B) :
    Measure.map (poissonizedCount B) (poissonizedLaw ν r) =
      poissonMeasure (r * (ν B).toNNReal) := by
  have hd : Pairwise (fun i j : Fin 1 => Disjoint B B) :=
    fun i j hij => (hij (Subsingleton.elim i j)).elim
  exact poissonSplit_marginal ν r (fun _ : Fin 1 => B) (fun _ => hB) hd 0

end Q32.PoissonThinning

#print axioms Q32.PoissonThinning.poisson_complexGenerating
#print axioms Q32.PoissonThinning.colorPhase
#print axioms Q32.PoissonThinning.colorPhase_one_add
#print axioms Q32.PoissonThinning.colorPhase_integral
#print axioms Q32.PoissonThinning.finiteSample_phase_product
#print axioms Q32.PoissonThinning.finiteCount
#print axioms Q32.PoissonThinning.finiteSample_exp_eq_product
#print axioms Q32.PoissonThinning.finiteSample_characteristic
#print axioms Q32.PoissonThinning.colorPhase_measurable
#print axioms Q32.PoissonThinning.finiteSample_prefix_law
#print axioms Q32.PoissonThinning.finiteSample_infinitePrefix_characteristic
#print axioms Q32.PoissonThinning.PoissonizedSample
#print axioms Q32.PoissonThinning.poissonizedLaw
#print axioms Q32.PoissonThinning.poissonizedLaw_probability
#print axioms Q32.PoissonThinning.poissonizedCount
#print axioms Q32.PoissonThinning.poissonizedCount_measurable
#print axioms Q32.PoissonThinning.poissonizedPhase
#print axioms Q32.PoissonThinning.poissonizedPhase_measurable
#print axioms Q32.PoissonThinning.poissonizedPhase_norm
#print axioms Q32.PoissonThinning.poissonizedPhase_integrable
#print axioms Q32.PoissonThinning.poissonized_characteristic
#print axioms Q32.PoissonThinning.poissonized_real_jointLaw
#print axioms Q32.PoissonThinning.poissonSplit_jointLaw
#print axioms Q32.PoissonThinning.poissonSplit_marginal
#print axioms Q32.PoissonThinning.poissonSplit_iIndepFun
#print axioms Q32.PoissonThinning.poissonSplit_countLaw
