import ConfigurationEventFiniteMeasures

/-! Finite sums of unit Dirac masses form a Borel subset of the full Giry
space. The image argument uses sorted finite tuples and a proved injection
into the countably separated subspace of finite measures. -/
noncomputable section
open Set MeasureTheory MeasurableSpace
open scoped Classical ENNReal BigOperators

namespace Q32.ConfigurationEventFiniteAtomic
open ConfigurationEventFiniteMeasures

def vectorMeasure {n : ℕ} (v : Fin n → Marked) : Config :=
  ∑ i : Fin n, Measure.dirac (v i)

theorem vectorMeasure_univ {n : ℕ} (v : Fin n → Marked) :
    vectorMeasure v univ = n := by
  simp [vectorMeasure]

theorem measurable_vectorMeasure (n : ℕ) : Measurable (@vectorMeasure n) := by
  exact Finset.measurable_sum _ fun i _ =>
    Measure.measurable_dirac.comp (measurable_pi_apply i)

def finiteVectorMeasure {n : ℕ} (v : Fin n → Marked) : FiniteConfig :=
  ⟨vectorMeasure v, by rw [vectorMeasure_univ]; exact ENNReal.natCast_lt_top n⟩

theorem measurable_finiteVectorMeasure (n : ℕ) :
    Measurable (@finiteVectorMeasure n) := (measurable_vectorMeasure n).subtype_mk

abbrev OrderedPoints (n : ℕ) :=
  {v : Fin n → Marked // Monotone (fun i => embeddingReal Marked (v i))}

theorem measurableSet_orderedPoints (n : ℕ) :
    MeasurableSet {v : Fin n → Marked |
      Monotone (fun i => embeddingReal Marked (v i))} := by
  have heq : {v : Fin n → Marked | Monotone (fun i => embeddingReal Marked (v i))} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i ≤ j,
        {v | embeddingReal Marked (v i) ≤ embeddingReal Marked (v j)} := by
    ext v
    simp [Monotone]
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le
      ((measurable_embeddingReal Marked).comp (measurable_pi_apply i))
      ((measurable_embeddingReal Marked).comp (measurable_pi_apply j))

instance orderedPoints_standardBorel (n : ℕ) : StandardBorelSpace (OrderedPoints n) := by
  letI : ∀ i : Fin n, StandardBorelSpace Marked := fun _ => inferInstance
  exact (measurableSet_orderedPoints n).standardBorel

def orderedMeasure {n : ℕ} (v : OrderedPoints n) : FiniteConfig :=
  finiteVectorMeasure v.val

theorem measurable_orderedMeasure (n : ℕ) : Measurable (@orderedMeasure n) :=
  (measurable_finiteVectorMeasure n).comp measurable_subtype_coe

private theorem listMeasure_eval_key (l : List Marked) (r : ℝ) :
    (l.map Measure.dirac).sum (embeddingReal Marked ⁻¹' {r}) =
      ((l.map (embeddingReal Marked)).count r : ℝ≥0∞) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Measure.add_apply, List.count_cons,
      Nat.cast_add]
    rw [ih, Measure.dirac_apply' _
      ((measurable_embeddingReal Marked) (measurableSet_singleton r))]
    by_cases ha : embeddingReal Marked a = r
    · simp [ha, Set.indicator, add_comm]
    · simp [ha, Ne.symm ha, Set.indicator, add_comm]

private theorem vectorMeasure_eval_key {n : ℕ} (v : Fin n → Marked) (r : ℝ) :
    vectorMeasure v (embeddingReal Marked ⁻¹' {r}) =
      ((List.ofFn (fun i => embeddingReal Marked (v i))).count r : ℝ≥0∞) := by
  simpa only [List.map_ofFn, List.sum_ofFn, vectorMeasure, Function.comp_def] using
    listMeasure_eval_key (List.ofFn v) r

theorem orderedMeasure_injective (n : ℕ) : Function.Injective (@orderedMeasure n) := by
  intro v w h
  have he : vectorMeasure v.val = vectorMeasure w.val := congrArg Subtype.val h
  have hp : (List.ofFn (fun i => embeddingReal Marked (v.val i))).Perm
      (List.ofFn (fun i => embeddingReal Marked (w.val i))) := by
    apply List.perm_iff_count.mpr
    intro r
    have hr := congrArg (fun η : Config => η (embeddingReal Marked ⁻¹' {r})) he
    rw [vectorMeasure_eval_key, vectorMeasure_eval_key] at hr
    exact_mod_cast hr
  have hl := hp.eq_of_sortedLE v.property.sortedLE_ofFn w.property.sortedLE_ofFn
  have hf := List.ofFn_inj.mp hl
  apply Subtype.ext
  funext i
  exact (measurableEmbedding_embeddingReal Marked).injective (congrFun hf i)

theorem ordered_representative {n : ℕ} (v : Fin n → Marked) :
    ∃ (m : ℕ) (u : OrderedPoints m), (orderedMeasure u).val = vectorMeasure v := by
  letI : LinearOrder Marked := LinearOrder.lift' (embeddingReal Marked)
    (measurableEmbedding_embeddingReal Marked).injective
  let l := (List.ofFn v).mergeSort (· ≤ ·)
  have hs : l.SortedLE := List.sortedLE_mergeSort
  let u : OrderedPoints l.length := ⟨l.get, by
    change Monotone l.get
    exact hs.monotone_get⟩
  refine ⟨l.length, u, ?_⟩
  change vectorMeasure l.get = vectorMeasure v
  calc
    vectorMeasure l.get = (l.map Measure.dirac).sum := by
      unfold vectorMeasure
      rw [← List.sum_ofFn]
      change (List.ofFn (Measure.dirac ∘ l.get)).sum = (l.map Measure.dirac).sum
      rw [← List.map_ofFn, List.ofFn_get]
    _ = ((List.ofFn v).map Measure.dirac).sum :=
      ((List.mergeSort_perm (List.ofFn v) (· ≤ ·)).map Measure.dirac).sum_eq
    _ = vectorMeasure v := by
      simp only [List.map_ofFn, List.sum_ofFn, vectorMeasure, Function.comp_def]

theorem measurableSet_finiteAtomic_finite :
    MeasurableSet {η : FiniteConfig | ∃ (n : ℕ) (v : Fin n → Marked),
      η.val = vectorMeasure v} := by
  have heq : {η : FiniteConfig | ∃ (n : ℕ) (v : Fin n → Marked),
      η.val = vectorMeasure v} = ⋃ n : ℕ, range (@orderedMeasure n) := by
    ext η
    constructor
    · rintro ⟨n, v, hv⟩
      obtain ⟨m, u, hu⟩ := ordered_representative v
      exact mem_iUnion.mpr ⟨m, u, Subtype.ext (hu.trans hv.symm)⟩
    · rintro h
      obtain ⟨n, u, rfl⟩ := mem_iUnion.mp h
      exact ⟨n, u.val, rfl⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n =>
    ((measurable_orderedMeasure n).measurableEmbedding
      (orderedMeasure_injective n)).measurableSet_range

theorem measurableSet_finiteAtomic :
    MeasurableSet {η : Config | ∃ (n : ℕ) (v : Fin n → Marked), η = vectorMeasure v} := by
  have heq : {η : Config | ∃ (n : ℕ) (v : Fin n → Marked), η = vectorMeasure v} =
      Subtype.val '' {η : FiniteConfig | ∃ (n : ℕ) (v : Fin n → Marked),
        η.val = vectorMeasure v} := by
    ext η
    constructor
    · rintro ⟨n, v, rfl⟩
      exact ⟨finiteVectorMeasure v, ⟨n, v, rfl⟩, rfl⟩
    · rintro ⟨ξ, ⟨n, v, hv⟩, rfl⟩
      exact ⟨n, v, hv⟩
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe measurableSet_finiteConfig).measurableSet_image.mpr
    measurableSet_finiteAtomic_finite

#print axioms Q32.ConfigurationEventFiniteAtomic.measurableSet_finiteAtomic
end Q32.ConfigurationEventFiniteAtomic
