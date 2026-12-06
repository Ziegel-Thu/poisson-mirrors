import Q32PointwiseToGraph
import ChartOrbitPointwise
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Local identity only along pieces that stay inside one original chart. -/
def Q32ShortChartIncrementLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) : Prop :=
  ∀ a b : PhaseL2 surface μ, HasLocalTransport surface a b →
  ∀ (e : DirectionChart (RegularPart X sing)) (t : ℝ), 0 ≤ t →
    ∀ᵐ z ∂μ.liouville, z ∈ F.good →
      (∀ r ∈ Icc 0 t, directionProj surface.regularFlat (F.map r z) ∈ e.val.source) →
      a (F.map t z) - a z = ∫ r in (0 : ℝ)..t, b (F.map r z)

def Q32OrbitTimeIntegrabilityLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) : Prop :=
  ∀ (b : PhaseL2 surface μ) (t : ℝ), ∀ᵐ z ∂μ.liouville,
    IntervalIntegrable (fun r => b (F.map r z)) volume 0 t

theorem q32_good_flow_base_continuous (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (z : RegularPhase surface) (hz : z ∈ F.good) :
    Continuous (fun t : ℝ => directionProj surface.regularFlat (F.map t z)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have h₀ := good_flow_base_continuousAt_zero surface μ F (F.map t z) ((F.good_invariant t z).mp hz)
  have hh := h₀.comp_of_eq (f := fun r : ℝ => r-t) (x := t)
    (continuousAt_id.sub continuousAt_const) (sub_self t)
  have heq : (fun r : ℝ => directionProj surface.regularFlat (F.map (r-t) (F.map t z))) =
      (fun r : ℝ => directionProj surface.regularFlat (F.map r z)) := by
    funext r
    rw [← F.add,sub_add_cancel]
  have hh' : ContinuousAt (fun r : ℝ => directionProj surface.regularFlat (F.map (r-t) (F.map t z))) t := by
    exact hh
  rwa [heq] at hh'

/-- Compactness chooses an equal mesh from the countable family of all
integer subdivisions, with each step inside a member of the given cover. -/
private theorem q32_equal_mesh_in_cover {I : Type*} (U : I → Set ℝ)
    (t : ℝ) (ht : 0 ≤ t) (hU : ∀ i, IsOpen (U i)) (hcov : Icc 0 t ⊆ ⋃ i, U i) :
    ∃ n : ℕ, ∀ k : ℕ, k < n+1 →
      ∃ i, Icc ((k:ℝ) * (t/(n+1:ℕ))) (((k+1:ℕ):ℝ) * (t/(n+1:ℕ))) ⊆ U i := by
  obtain ⟨ε,hε,he⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hU hcov
  obtain ⟨n,hn⟩ := exists_nat_gt (t / ε)
  let d := t / (n+1:ℕ)
  have hn1 : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  have hd : 0 ≤ d := div_nonneg ht hn1.le
  have hdε : d < ε := by
    apply (div_lt_iff₀ hn1).2
    have hh := (div_lt_iff₀ hε).1 hn
    push_cast at *
    nlinarith
  have hEnd : ((n+1:ℕ):ℝ) * d = t := by
    exact mul_div_cancel₀ t (ne_of_gt hn1)
  refine ⟨n,fun k hk => ?_⟩
  have hk' : (k:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hk.le
  obtain ⟨i,hi⟩ := he ((k:ℝ)*d) ⟨mul_nonneg (by positivity) hd, by
    rw [← hEnd]; gcongr⟩
  refine ⟨i,fun r hr => hi ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.1)]
  have hdiff : r - (k:ℝ)*d ≤ d := by
    have hh : r ≤ ((k:ℝ)+1) * d := by exact_mod_cast hr.2
    nlinarith
  exact hdiff.trans_lt hdε

theorem q32_localIncrement_of_two_leaves (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (hloc : Q32ShortChartIncrementLeaf surface μ F)
    (hint : Q32OrbitTimeIntegrabilityLeaf surface μ F) : Q32LocalIncrementLeaf surface μ F := by
  letI : ProperSpace X := surface.proper
  intro a b htransport
  obtain ⟨C,hC,_,hcover⟩ := direction_countable_chart_cover surface.regularFlat
  letI : Countable C := hC.to_subtype
  have hg : ∀ᵐ z ∂μ.liouville, z ∈ F.good := by
    rw [ae_iff]
    exact F.good_conull
  have hp (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ z ∂μ.liouville,
        a (F.map t z) - a z = ∫ r in (0 : ℝ)..t, b (F.map r z) := by
    let d (n : ℕ) := t / (n+1:ℕ)
    let T (n k : ℕ) := (k:ℝ)*d n
    have hd (n) : 0 ≤ d n := by exact div_nonneg ht (by positivity)
    have hE (n) : T n (n+1) = t := by
      have hpos : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
      exact mul_div_cancel₀ t (ne_of_gt hpos)
    have hstep (n k : ℕ) (e : C) :=
      (F.preserving (T n k)).quasiMeasurePreserving.tendsto_ae
        (hloc a b htransport e.val (d n) (hd n))
    have hsteps := ae_all_iff.mpr (fun n : ℕ => ae_all_iff.mpr (fun k : ℕ =>
      ae_all_iff.mpr (fun e : C => hstep n k e)))
    filter_upwards [hg, hint b t, hsteps] with z hz hzint hstepz
    let U (e : C) := (fun r => directionProj surface.regularFlat (F.map r z)) ⁻¹' e.val.val.source
    have hU (e : C) : IsOpen (U e) :=
      e.val.val.open_source.preimage (q32_good_flow_base_continuous surface μ F z hz)
    have hcov : Icc 0 t ⊆ ⋃ e : C, U e := by
      intro r _
      have hm : F.map r z ∈ (⋃ e ∈ C, {q | directionProj surface.regularFlat q ∈ e.val.source}) := by
        rw [hcover]; trivial
      simp only [mem_iUnion, mem_setOf_eq] at hm
      obtain ⟨e,he,hp⟩ := hm
      exact mem_iUnion.mpr ⟨⟨e,he⟩,hp⟩
    obtain ⟨n,hn⟩ := q32_equal_mesh_in_cover U t ht hU hcov
    have hT0 : T n 0 = 0 := by simp [T]
    have hTsucc (k : ℕ) : T n (k+1) = T n k + d n := by simp [T,add_mul]
    have hTpos (k : ℕ) : 0 ≤ T n k := mul_nonneg (by positivity) (hd n)
    have hTle (k : ℕ) (hk : k ≤ n+1) : T n k ≤ t := by
      have hk' : (k:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hk
      rw [← hE n]
      exact mul_le_mul_of_nonneg_right hk' (hd n)
    have hj (k : ℕ) (hk : k < n+1) :
        a (F.map (T n (k+1)) z) - a (F.map (T n k) z) =
          ∫ r in T n k..T n (k+1), b (F.map r z) := by
      obtain ⟨e,he⟩ := hn k hk
      have hi := hstepz n k e ((F.good_invariant (T n k) z).mp hz) (by
        intro r hr
        rw [← F.add]
        exact he (show r + T n k ∈ Icc (T n k) (T n (k+1)) from
          ⟨by linarith [hr.1], by linarith [hr.2,hTsucc k]⟩))
      simp_rw [← F.add] at hi
      rw [intervalIntegral.integral_comp_add_right (fun r => b (F.map r z)), zero_add, add_comm (d n), ← hTsucc k] at hi
      exact hi
    have accum (k : ℕ) (hk : k ≤ n+1) :
        a (F.map (T n k) z) - a z = ∫ r in (0:ℝ)..T n k, b (F.map r z) := by
      induction k with
      | zero => simp [hT0,F.zero]
      | succ k ih =>
        have hk' : k < n+1 := by omega
        have hprev := ih hk'.le
        have hnext := hj k hk'
        have h₁ : IntervalIntegrable (fun r => b (F.map r z)) volume 0 (T n k) := hzint.mono_set (by
          rw [uIcc_of_le ht, uIcc_of_le (hTpos k)]
          exact Icc_subset_Icc le_rfl (hTle k hk'.le))
        have h₂ : IntervalIntegrable (fun r => b (F.map r z)) volume (T n k) (T n (k+1)) := hzint.mono_set (by
          rw [uIcc_of_le ht, uIcc_of_le (by rw [hTsucc]; linarith [hd n])]
          exact Icc_subset_Icc (hTpos k) (hTle (k+1) hk))
        rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,← hprev,← hnext]
        abel
    simpa only [hE] using accum (n+1) le_rfl
  intro t
  by_cases ht : 0 ≤ t
  · exact hp t ht
  · have hneg : 0 ≤ -t := by linarith
    filter_upwards [(F.preserving t).quasiMeasurePreserving.tendsto_ae (hp (-t) hneg)]
      with z hz
    change a (F.map (-t) (F.map t z)) - a (F.map t z) =
      ∫ r in (0:ℝ)..(-t), b (F.map r (F.map t z)) at hz
    simp_rw [← F.add] at hz
    rw [neg_add_cancel,F.zero,intervalIntegral.integral_comp_add_right (fun r => b (F.map r z)),zero_add,neg_add_cancel] at hz
    have heq : (∫ r in (0:ℝ)..t, b (F.map r z)) = -(∫ r in t..(0:ℝ), b (F.map r z)) :=
      intervalIntegral.integral_symm (f := fun r => b (F.map r z)) t 0
    rw [heq,← hz,neg_sub]

#print axioms q32_localIncrement_of_two_leaves
end Q32.FlatSurface.FourierParallel
