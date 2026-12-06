import PoissonCandidateLaws
import ProbabilityPoissonThinning

/-! The finite active marked points in one actual grid cell, and the laws
obtained by applying Poisson thinning to the cell's Poissonized sample. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators NNReal ENNReal
open Q32.PoissonModel Q32.PoissonThinning

namespace Q32.CellCounts

def regionPreimage (z : Grid) (B : Set (Plane × Inclination)) : Set Candidate :=
  {c | (gridShift z + c.1.val, c.2) ∈ B}

def cellCount (B : Set (Plane × Inclination)) (z : Grid) (ω : Raw) : ℕ :=
  ∑ k : Fin (count ω z), if (point ω (z, k.val), mark ω (z, k.val)) ∈ B then 1 else 0

def cellIntensity (μ : Measure Inclination) (z : Grid)
    (B : Set (Plane × Inclination)) : ℝ≥0∞ :=
  (((volume : Measure Plane).restrict (cell z)).prod μ) B

theorem cellCount_eq_poissonizedCount (B : Set (Plane × Inclination)) (z : Grid)
    (ω : Raw) :
    cellCount B z ω = poissonizedCount (regionPreimage z B) (ω z) := by
  rfl

theorem regionPreimage_measurable (z : Grid) {B : Set (Plane × Inclination)}
    (hB : MeasurableSet B) : MeasurableSet (regionPreimage z B) := by
  exact hB.preimage ((measurable_const.add
    (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd)

theorem candidateLaw_regionPreimage (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (z : Grid) {B : Set (Plane × Inclination)} (hB : MeasurableSet B) :
    candidateLaw μ (regionPreimage z B) = cellIntensity μ z B := by
  have hm : Measurable (fun x : Local => gridShift z + x.val) :=
    measurable_const.add measurable_subtype_coe
  have hmp : Measurable (Prod.map (fun x : Local => gridShift z + x.val)
      (id : Inclination → Inclination)) := (hm.comp measurable_fst).prodMk measurable_snd
  calc
    candidateLaw μ (regionPreimage z B) =
        Measure.map (Prod.map (fun x : Local => gridShift z + x.val) id)
          (candidateLaw μ) B := by
            rw [Measure.map_apply hmp hB]
            rfl
    _ = cellIntensity μ z B := by
      rw [candidateLaw, ← Measure.map_prod_map localLaw μ hm measurable_id,
        translated_localLaw, Measure.map_id]
      rfl

theorem cellCount_measurable (B : Set (Plane × Inclination)) (hB : MeasurableSet B)
    (z : Grid) : Measurable (cellCount B z) := by
  change Measurable (fun ω : Raw => poissonizedCount (regionPreimage z B) (ω z))
  exact (poissonizedCount_measurable (regionPreimage z B)
    (regionPreimage_measurable z hB)).comp
      (show Measurable (fun ω : Raw => ω z) from measurable_pi_apply z)

theorem cellCount_law (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (B : Set (Plane × Inclination)) (hB : MeasurableSet B) (z : Grid) :
    Measure.map (cellCount B z) (rawLaw μ) =
      poissonMeasure (cellIntensity μ z B).toNNReal := by
  calc
    Measure.map (cellCount B z) (rawLaw μ) =
        Measure.map (poissonizedCount (regionPreimage z B)) (cellLaw μ) := by
      rw [← rawLaw_cell μ z, Measure.map_map
        (poissonizedCount_measurable _ (regionPreimage_measurable z hB))
        (measurable_pi_apply z)]
      congr 1
    _ = poissonMeasure (cellIntensity μ z B).toNNReal := by
      change Measure.map (poissonizedCount (regionPreimage z B))
        (poissonizedLaw (candidateLaw μ) 1) = _
      rw [poissonSplit_countLaw _ _ _ (regionPreimage_measurable z hB), one_mul,
        candidateLaw_regionPreimage μ z hB]

theorem cellCount_jointLaw (μ : Measure Inclination) [IsProbabilityMeasure μ]
    {n : ℕ} (B : Fin n → Set (Plane × Inclination))
    (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (z : Grid) :
    Measure.map (fun ω => fun i => cellCount (B i) z ω) (rawLaw μ) =
      Measure.pi (fun i => poissonMeasure (cellIntensity μ z (B i)).toNNReal) := by
  have hm (i : Fin n) : MeasurableSet (regionPreimage z (B i)) :=
    regionPreimage_measurable z (hB i)
  have hdis : Pairwise (fun i j => Disjoint (regionPreimage z (B i))
      (regionPreimage z (B j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro c hi hj
    exact Set.disjoint_left.mp (hd hij) hi hj
  calc
    Measure.map (fun ω => fun i => cellCount (B i) z ω) (rawLaw μ) =
        Measure.map (fun p : CellSample => fun i =>
          poissonizedCount (regionPreimage z (B i)) p) (cellLaw μ) := by
      rw [← rawLaw_cell μ z, Measure.map_map
        (measurable_pi_iff.mpr (fun i => poissonizedCount_measurable _ (hm i)))
        (measurable_pi_apply z)]
      congr 1
    _ = Measure.pi (fun i => poissonMeasure (cellIntensity μ z (B i)).toNNReal) := by
      change Measure.map (fun p : PoissonizedSample Candidate => fun i =>
        poissonizedCount (regionPreimage z (B i)) p)
        (poissonizedLaw (candidateLaw μ) 1) = _
      rw [poissonSplit_jointLaw (candidateLaw μ) 1 (fun i => regionPreimage z (B i))
        hm hdis]
      simp only [one_mul, candidateLaw_regionPreimage μ z (hB _)]

theorem cellCount_iIndepFun (μ : Measure Inclination) [IsProbabilityMeasure μ]
    {n : ℕ} (B : Fin n → Set (Plane × Inclination))
    (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (z : Grid) :
    iIndepFun (fun i => cellCount (B i) z) (rawLaw μ) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (cellCount_measurable (B i) (hB i) z).aemeasurable)).mpr
  simp_rw [cellCount_law μ _ (hB _) z]
  exact cellCount_jointLaw μ B hB hd z

end Q32.CellCounts

#print axioms Q32.CellCounts.regionPreimage
#print axioms Q32.CellCounts.cellCount
#print axioms Q32.CellCounts.cellIntensity
#print axioms Q32.CellCounts.cellCount_eq_poissonizedCount
#print axioms Q32.CellCounts.regionPreimage_measurable
#print axioms Q32.CellCounts.candidateLaw_regionPreimage
#print axioms Q32.CellCounts.cellCount_measurable
#print axioms Q32.CellCounts.cellCount_law
#print axioms Q32.CellCounts.cellCount_jointLaw
#print axioms Q32.CellCounts.cellCount_iIndepFun
