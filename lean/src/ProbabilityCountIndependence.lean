import ProbabilityCellCounts
import ProbabilityCountingMeasure
import ProbabilityTotalCounts

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Classical
open Q32.PoissonModel Q32.PoissonThinning Q32.CellCounts

namespace Q32.CountIndependence

/-- Measurable, row-independent arrays with independent entries in each row have
independent entries when indexed by pairs. -/
theorem array_flat_independent {Ω ι κ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (μ : Measure Ω) (X : ι → κ → Ω → E)
    (hX : ∀ k i, Measurable (X k i))
    (hrows : iIndepFun (fun k ω i => X k i ω) μ)
    (hcolors : ∀ k, iIndepFun (X k) μ) :
    iIndepFun (fun q : ι × κ => X q.1 q.2) μ :=
  iIndepFun_uncurry' hX hrows hcolors

/-- Regroup a flat independent array into independent columns.  No finiteness
assumption on the row index or on the common value space is needed. -/
theorem array_columns_independent {Ω ι κ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → κ → Ω → E) (hX : ∀ k i, Measurable (X k i))
    (hflat : iIndepFun (fun q : ι × κ => X q.1 q.2) μ) :
    iIndepFun (fun i ω k => X k i ω) μ := by
  have hswap : iIndepFun (fun q : κ × ι => X q.2 q.1) μ :=
    hflat.precomp (Equiv.prodComm κ ι).injective
  have hmarg (i : κ) :
      μ.map (fun ω k => X k i ω) = Measure.infinitePi (fun k => μ.map (X k i)) := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun k => hX k i)).mp
    exact hflat.precomp (g := fun k : ι => (k, i)) (fun a b h => congrArg Prod.fst h)
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun i => measurable_pi_iff.mpr fun k => hX k i)).mpr
  simp_rw [hmarg]
  have hmap := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun q : κ × ι => hX q.2 q.1)).mp hswap
  have hcast := congrArg (Measure.map (MeasurableEquiv.curry κ ι E)) hmap
  rw [Measure.map_map (MeasurableEquiv.curry κ ι E).measurable
    (measurable_pi_iff.mpr (fun q => hX q.2 q.1))] at hcast
  haveI (i : κ) (k : ι) : IsProbabilityMeasure (μ.map (X k i)) :=
    Measure.isProbabilityMeasure_map (hX k i).aemeasurable
  rw [Measure.infinitePi_map_curry (fun i k => μ.map (X k i))] at hcast
  exact hcast

/-- Extended sum of a countable family of natural numbers is measurable. -/
theorem enatTsumNat_measurable {ι : Type*} [Countable ι] :
    Measurable (fun v : ι → ℕ => ∑' k, (v k : ℕ∞)) := by
  have hemb : MeasurableEmbedding ENat.toENNReal :=
    ⟨ENat.toENNReal_strictMono.injective, measurable_of_countable _,
      fun s _ => ((Set.to_countable s).image ENat.toENNReal).measurableSet⟩
  apply hemb.measurable_comp_iff.mp
  have hm : Measurable (fun v : ι → ℕ => ∑' k, ((v k : ℕ∞) : ℝ≥0∞)) :=
    Measurable.tsum fun k => (measurable_of_countable
      (fun a : ℕ => ((a : ℕ∞) : ℝ≥0∞))).comp (measurable_pi_apply k)
  convert hm using 1
  funext v
  exact ENat.isClosedEmbedding_toENNReal.map_tsum (fun k : ι => (v k : ℕ∞))
    (g := ENat.toENNRealRingHom.toAddMonoidHom)

/-- Extended column sums remain independent, including when a sum is infinite. -/
theorem array_column_sums_independent {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Countable ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → κ → Ω → ℕ) (hX : ∀ k i, Measurable (X k i))
    (hrows : iIndepFun (fun k ω i => X k i ω) μ)
    (hcolors : ∀ k, iIndepFun (X k) μ) :
    iIndepFun (fun i ω => ∑' k, (X k i ω : ℕ∞)) μ := by
  exact (array_columns_independent μ X hX (array_flat_independent μ X hX hrows hcolors)).comp
    (fun _ (v : ι → ℕ) => ∑' k, (v k : ℕ∞)) (fun _ => enatTsumNat_measurable)

/-- Count vectors from distinct cells are independent: every vector is a
measurable function of its own actual cell coordinate. -/
theorem cellCount_rows_independent (μ : Measure Inclination) [IsProbabilityMeasure μ]
    {n : ℕ} (B : Fin n → Set (Plane × Inclination))
    (hB : ∀ i, MeasurableSet (B i)) :
    iIndepFun (fun z (ω : Raw) i => cellCount (B i) z ω) (rawLaw μ) := by
  have hrows := (rawLaw_cells_independent μ).comp
    (fun z (p : CellSample) i => poissonizedCount (regionPreimage z (B i)) p)
    (fun z => measurable_pi_iff.mpr fun i =>
      poissonizedCount_measurable _ (regionPreimage_measurable z (hB i)))
  have heq : (fun z (ω : Raw) i => poissonizedCount (regionPreimage z (B i)) (ω z)) =
      (fun z (ω : Raw) i => cellCount (B i) z ω) := by
    funext z ω i
    exact (cellCount_eq_poissonizedCount (B i) z ω).symm
  rw [← heq]
  exact hrows

/-- All cell/color counts are independent; the within-cell step is the actual
Poisson thinning bridge, not independence of individual active indicators. -/
theorem cellCount_array_independent (μ : Measure Inclination) [IsProbabilityMeasure μ]
    {n : ℕ} (B : Fin n → Set (Plane × Inclination))
    (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) :
    iIndepFun (fun q : Grid × Fin n => cellCount (B q.2) q.1) (rawLaw μ) :=
  array_flat_independent (rawLaw μ) (fun z i => cellCount (B i) z)
    (fun z i => cellCount_measurable (B i) (hB i) z)
    (cellCount_rows_independent μ B hB) (cellCount_iIndepFun μ B hB hd)

/-- Vectors of cell counts for different colors are independent. -/
theorem cellCount_columns_independent (μ : Measure Inclination) [IsProbabilityMeasure μ]
    {n : ℕ} (B : Fin n → Set (Plane × Inclination))
    (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) :
    iIndepFun (fun i (ω : Raw) z => cellCount (B i) z ω) (rawLaw μ) :=
  array_columns_independent (rawLaw μ) (fun z i => cellCount (B i) z)
    (fun z i => cellCount_measurable (B i) (hB i) z)
    (cellCount_array_independent μ B hB hd)

/-- The extended sums of the actual cell counts are independent, without any
finite-intensity assumption. -/
theorem cellCount_tsum_independent (μ : Measure Inclination) [IsProbabilityMeasure μ]
    {n : ℕ} (B : Fin n → Set (Plane × Inclination))
    (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) :
    iIndepFun (fun i (ω : Raw) => ∑' z : Grid, (cellCount (B i) z ω : ℕ∞))
      (rawLaw μ) :=
  (cellCount_columns_independent μ B hB hd).comp
    (fun _ (v : Grid → ℕ) => ∑' z, (v z : ℕ∞)) (fun _ => enatTsumNat_measurable)

/-- Actual extended total counts of disjoint measurable regions are independent,
without a finite-intensity hypothesis. -/
theorem totalCount_enat_independent (μ : Measure Inclination) [IsProbabilityMeasure μ]
    {n : ℕ} (B : Fin n → Set (Plane × Inclination))
    (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) :
    iIndepFun (fun i => Q32.PoissonModel.totalCount (B i)) (rawLaw μ) := by
  have he : (fun i (ω : Raw) => Q32.PoissonModel.totalCount (B i) ω) =
      (fun i (ω : Raw) => ∑' z : Grid, (cellCount (B i) z ω : ℕ∞)) := by
    funext i ω
    rw [Q32.PoissonModel.totalCount_eq_sum_cells]
    apply tsum_congr
    intro z
    simp only [cellCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [he]
  exact cellCount_tsum_independent μ B hB hd

/-- The natural-valued observables are independent as measurable images of the
extended counts.  This remains true even when a count can be infinite; in that
case `ENat.toNat` maps infinity to zero. -/
theorem totalCount_independent (μ : Measure Inclination) [IsProbabilityMeasure μ]
    {n : ℕ} (B : Fin n → Set (Plane × Inclination))
    (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) :
    iIndepFun (fun i ω => (Q32.PoissonModel.totalCount (B i) ω).toNat) (rawLaw μ) :=
  (totalCount_enat_independent μ B hB hd).comp
    (fun _ => ENat.toNat) (fun _ => measurable_of_countable _)

/-- Disjoint measurable regions of finite intensity have the product of their
actual Poisson total-count laws. -/
theorem totalCount_jointLaw (μ : Measure Inclination) [IsProbabilityMeasure μ]
    {n : ℕ} (B : Fin n → Set (Plane × Inclination))
    (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hfin : ∀ i, Q32.PoissonModel.intensity μ (B i) ≠ ⊤) :
    Measure.map (fun ω => fun i => (Q32.PoissonModel.totalCount (B i) ω).toNat)
      (rawLaw μ) =
      Measure.pi (fun i => poissonMeasure (Q32.PoissonModel.intensity μ (B i)).toNNReal) := by
  calc
    _ = Measure.pi (fun i => Measure.map
        (fun ω => (Q32.PoissonModel.totalCount (B i) ω).toNat) (rawLaw μ)) :=
      (iIndepFun_iff_map_fun_eq_pi_map
        (fun i => (Q32.PoissonModel.totalCount_toNat_measurable (B i) (hB i)).aemeasurable)).mp
          (totalCount_independent μ B hB hd)
    _ = _ := by
      congr 1
      funext i
      exact (Q32.TotalCounts.totalCount_poisson μ (B i) (hB i) (hfin i)).2

#print axioms totalCount_jointLaw
#print axioms totalCount_enat_independent
#print axioms totalCount_independent
#print axioms cellCount_rows_independent
#print axioms cellCount_array_independent
#print axioms cellCount_columns_independent
#print axioms cellCount_tsum_independent
#print axioms array_flat_independent
#print axioms array_columns_independent
#print axioms enatTsumNat_measurable
#print axioms array_column_sums_independent

end Q32.CountIndependence
