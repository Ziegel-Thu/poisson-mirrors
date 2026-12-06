import BilliardMeasurable

/-!
Multiplicity-preserving matching of two actual raw samples with the same
marked counting measure.  Finite atom fibers are obtained from spatial local
finiteness, so repeated atoms are retained rather than collapsed to a support.
This module is independent of configuration-event and rotation interfaces.
-/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal BigOperators

namespace Q32.ActiveSlotMatching

/-- A singleton's mass in a sum of Dirac measures is the size of its finite
fiber, with every source index counted separately. -/
theorem sum_dirac_singleton_eq_fiber_card
    {I X : Type*} [Countable I] [MeasurableSpace X] [MeasurableSingletonClass X]
    (f : I → X) (x : X) (hf : {i | f i = x}.Finite) :
    (Measure.sum (fun i => Measure.dirac (f i))) {x} =
      (Nat.card {i // f i = x} : ℝ≥0∞) := by
  letI : Fintype {i : I // f i = x} := hf.fintype
  rw [Measure.sum_apply _ (measurableSet_singleton x)]
  calc
    (∑' i, (Measure.dirac (f i)) {x}) =
        ∑' i, ({j : I | f j = x}.indicator (fun _ => (1 : ℝ≥0∞))) i := by
      apply tsum_congr
      intro i
      by_cases hi : f i = x <;>
        simp [Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator, hi]
    _ = ∑' i : {i // f i = x}, (1 : ℝ≥0∞) :=
      (tsum_subtype {i : I | f i = x} (fun _ : I => (1 : ℝ≥0∞))).symm
    _ = _ := by simp [tsum_fintype, Nat.card_eq_fintype_card]

/-- Equal counting measures and finite fibers give a bijection that preserves
the observed atom, not merely an equivalence of the sets of distinct atoms. -/
theorem equiv_of_equal_dirac_sums
    {I J X : Type*} [Countable I] [Countable J]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (f : I → X) (g : J → X)
    (hf : ∀ x, {i | f i = x}.Finite) (hg : ∀ x, {j | g j = x}.Finite)
    (h : Measure.sum (fun i => Measure.dirac (f i)) =
      Measure.sum (fun j => Measure.dirac (g j))) :
    ∃ e : I ≃ J, ∀ i, g (e i) = f i := by
  have hcard (x : X) : Nat.card {i // f i = x} = Nat.card {j // g j = x} := by
    have heval := congrArg (fun m : Measure X => m {x}) h
    rw [sum_dirac_singleton_eq_fiber_card f x (hf x),
      sum_dirac_singleton_eq_fiber_card g x (hg x)] at heval
    exact_mod_cast heval
  let fibers (x : X) : {i // f i = x} ≃ {j // g j = x} := by
    letI : Fintype {i : I // f i = x} := (hf x).fintype
    letI : Fintype {j : J // g j = x} := (hg x).fintype
    exact Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hcard x)
  exact ⟨Equiv.ofFiberEquiv fibers, Equiv.ofFiberEquiv_map fibers⟩

/-- Actual atom attached to an active labelled slot. -/
def observation (ω : PoissonModel.Raw) (s : PoissonModel.ActiveSlot ω) :
    PoissonModel.Marked := (PoissonModel.point ω s.val, PoissonModel.mark ω s.val)

/-- Each atom has finite multiplicity, for every raw sample, by the existing
compact-local-finiteness theorem applied to its spatial singleton. -/
theorem observation_fiber_finite (ω : PoissonModel.Raw) (p : PoissonModel.Marked) :
    {s : PoissonModel.ActiveSlot ω | observation ω s = p}.Finite := by
  apply (PoissonModel.finite_active_points_in_compact ω {p.1} isCompact_singleton).subset
  intro s hs
  exact Set.mem_singleton_iff.mpr (congrArg Prod.fst hs)

/-- Restrict the fixed-slot Dirac sum to the subtype of actual active slots. -/
theorem counting_eq_sum_observation (ω : PoissonModel.Raw) :
    PoissonModel.counting ω = Measure.sum (fun s : PoissonModel.ActiveSlot ω =>
      Measure.dirac (observation ω s)) := by
  ext B hB
  rw [PoissonModel.counting, Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  calc
    _ = ∑' s : PoissonModel.Slot,
        ({t : PoissonModel.Slot | PoissonModel.active ω t}.indicator
          (fun t => (Measure.dirac (PoissonModel.point ω t, PoissonModel.mark ω t)) B)) s := by
      apply tsum_congr
      intro s
      by_cases hs : PoissonModel.active ω s <;> simp [hs, Set.indicator]
    _ = _ := (tsum_subtype {s : PoissonModel.Slot | PoissonModel.active ω s}
      (fun s => (Measure.dirac (PoissonModel.point ω s, PoissonModel.mark ω s)) B)).symm

/-- The actual counting equality is fed into the finite-fiber matching theorem. -/
theorem activeSlot_matching (ω ω' : PoissonModel.Raw)
    (h : PoissonModel.counting ω = PoissonModel.counting ω') :
    ∃ e : PoissonModel.ActiveSlot ω ≃ PoissonModel.ActiveSlot ω',
      ∀ s, observation ω' (e s) = observation ω s := by
  apply equiv_of_equal_dirac_sums (observation ω) (observation ω')
    (observation_fiber_finite ω) (observation_fiber_finite ω')
  rw [← counting_eq_sum_observation, ← counting_eq_sum_observation, h]

#print axioms Q32.ActiveSlotMatching.sum_dirac_singleton_eq_fiber_card
#print axioms Q32.ActiveSlotMatching.equiv_of_equal_dirac_sums
#print axioms Q32.ActiveSlotMatching.observation_fiber_finite
#print axioms Q32.ActiveSlotMatching.counting_eq_sum_observation
#print axioms Q32.ActiveSlotMatching.activeSlot_matching

end Q32.ActiveSlotMatching
