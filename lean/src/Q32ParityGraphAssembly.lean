import Q32WeakFlowGraph
import Q32AngularProjection

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem parity_sum_endpoint {V : Type*} [AddCommGroup V]
    (P B : ℤ → V) (m : ℤ) (hr : ∀ j, P j + B (j+2) = 0) (N : ℕ) :
    (∑ n ∈ Finset.range (N+1), (P (m+2*(n:ℤ)) + B (m+2*(n:ℤ)))) =
      B m + P (m+2*(N:ℤ)) := by
  induction N with
  | zero => simp [add_comm]
  | succ n hn =>
    rw [Finset.sum_range_succ,hn]
    have hh := hr (m+2*(n:ℤ))
    have he : m + 2 * ((n+1:ℕ):ℤ) = m + 2 * (n:ℤ) + 2 := by omega
    rw [← he] at hh
    calc
      _ = (B m + P ↑(m+2*(n:ℤ))) +
          (P (m+2*((n+1:ℕ):ℤ)) + B (m+2*((n+1:ℕ):ℤ))) := rfl
      _ = B m + (P (m+2*(n:ℤ)) + B (m+2*((n+1:ℕ):ℤ))) +
          P (m+2*((n+1:ℕ):ℤ)) := by abel
      _ = _ := by rw [hh,add_zero]

/-- Genuine graph-domain statement for the one-ended angular parity tail.
The remaining premise is explicitly the actual strong derivative of
each included angular mode (and the angular type of its high endpoint). -/
theorem parityTail_graph_of_mode_graphs (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (a : PhaseL2 surface μ) (P B : ℤ → PhaseL2 surface μ)
    (m : ℤ) (C : ℝ)
    (hb : ∀ j, ‖P j‖ ≤ C)
    (hangle : ∀ j, AngularMode surface μ (j+1) (P j))
    (hr : ∀ j, P j + B (j+2) = 0)
    (hmode : ∀ j, HasDerivAt
      (fun t : ℝ => koopman surface μ F t (angularProjection surface μ j a))
      (P j + B j) 0) :
    HasDerivAt (fun t : ℝ => koopman surface μ F t
      (∑' n : ℕ, angularProjection surface μ (m+2*(n:ℤ)) a)) (B m) 0 := by
  let j (n : ℕ) : ℤ := m+2*(n:ℤ)
  let p (n : ℕ) := angularProjection surface μ (j n) a
  let U (n : ℕ) := ∑ i ∈ Finset.range (n+1), p i
  let V (n : ℕ) := B m + P (j n)
  have hj : Function.Injective j := fun _ _ h => by dsimp [j] at h; omega
  have hj' : Function.Injective (fun n => j n + 1) := fun _ _ h => hj (add_right_cancel h)
  have hs : Summable p := angularProjection_summable_injective surface μ a j hj
  have hU := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hweak (w : PhaseL2 surface μ) :
      Tendsto (fun n => inner ℂ w (V n)) atTop (𝓝 (inner ℂ w (B m))) := by
    have ht := angularMode_escape_weakly surface μ (fun n => j n+1) hj'
      (fun n => P (j n)) C (fun n => hb (j n)) (fun n => hangle (j n)) w
    simpa only [V,inner_add_right,add_zero] using
      (tendsto_const_nhds (x := inner ℂ w (B m))).add ht
  refine generator_graph_strong_weak_closed surface μ F U V _ _ hU hweak ?_
  intro n
  have hsum := HasDerivAt.fun_sum (u := Finset.range (n+1))
    (fun i _ => hmode (j i))
  have hendpoint : (∑ i ∈ Finset.range (n+1), (P (j i) + B (j i))) = V n :=
    parity_sum_endpoint P B m hr n
  have heq (t : ℝ) :
      (∑ i ∈ Finset.range (n+1), koopman surface μ F t (p i)) =
        koopman surface μ F t (U n) :=
    (map_sum (koopman surface μ F t) p _).symm
  change HasDerivAt (fun t : ℝ => ∑ i ∈ Finset.range (n+1), koopman surface μ F t (p i))
    (∑ i ∈ Finset.range (n+1), (P (j i) + B (j i))) 0 at hsum
  rw [hendpoint] at hsum
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall (fun t => (heq t).symm))

#print axioms parity_sum_endpoint
#print axioms parityTail_graph_of_mode_graphs
end Q32.FlatSurface.FourierParallel
