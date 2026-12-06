import GeometryReflectionSide

/-!
# Physical trajectory confinement from one-flight and one-collision lemmas

The proof follows the independent GlobalTrace specification, including its
finite free tail and its infinite clock-covering branch.
-/

noncomputable section
open Set
open scoped NNReal Topology Classical

namespace Q32.Geometry.TraceComponent

theorem startsInComponent_at_flight_prefix
    (E : MirrorEnvironment) (z : Phase) (q : ℕ → Phase) (T : ℕ → ℝ≥0)
    (hz : z.1 ∈ E.vacant) (hq : q 0 = z) (n : ℕ)
    (hs : ∀ k, k < n → ∃ i : E.Index,
      Billiard.FlightStep E (q k) (q (k + 1))
        ((T (k + 1) : ℝ) - (T k : ℝ)) i) :
    StartsInComponent E z.1 (q n) := by
  induction n with
  | zero => simpa only [hq] using initial_startsInComponent E z hz
  | succ n ih =>
      obtain ⟨i, hi⟩ := hs n (by omega)
      exact startsInComponent_after_flight E z.1 (q n) (q (n + 1)) _ i
        (ih (fun k hk => hs k (by omega))) hi

/-- Coverage by a later clock provides a particular containing leg. -/
theorem find_covering_leg (T : ℕ → ℝ≥0) (hT : T 0 = 0) (t : ℝ≥0)
    (n : ℕ) (ht : t ≤ T (n + 1)) :
    ∃ m, m ≤ n ∧ T m ≤ t ∧ t ≤ T (m + 1) := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simpa only [hT] using (zero_le : (0 : ℝ≥0) ≤ t), ht⟩
  | succ n ih =>
      by_cases h : t ≤ T (n + 1)
      · obtain ⟨m, hm, hlo, hhi⟩ := ih h
        exact ⟨m, by omega, hlo, hhi⟩
      · exact ⟨n + 1, le_rfl, le_of_not_ge h, ht⟩

/-- Every physical time belongs to a flight closure or to the free tail. -/
theorem globalTrace_mem_component_closure
    (E : MirrorEnvironment) (z : Phase) (X : ℝ≥0 → Plane)
    (hX : Billiard.GlobalTrace E z X) :
    ∀ t : ℝ≥0, X t ∈ closure (vacantComponent E z.1) := by
  obtain ⟨hz, q, T, hq, hT, h⟩ := hX
  have hleg (n : ℕ) (i : E.Index)
      (hg : StartsInComponent E z.1 (q n))
      (hf : Billiard.FlightStep E (q n) (q (n + 1))
        ((T (n + 1) : ℝ) - (T n : ℝ)) i)
      (t : ℝ≥0) (hlo : T n ≤ t) (hhi : t ≤ T (n + 1)) :
      Billiard.ray (q n) ((t : ℝ) - (T n : ℝ)) ∈
        closure (vacantComponent E z.1) := by
    apply ray_mem_component_closure_of_firstContact_germ E z.1 (q n) _ hg hf.1
    · exact sub_nonneg.mpr (by exact_mod_cast hlo)
    · exact sub_le_sub_right (by exact_mod_cast hhi) _
  rcases h with ⟨N, hs, hf, hl, ht⟩ | ⟨hs, hc, hl⟩
  · intro t
    by_cases htail : T N ≤ t
    · rw [ht t htail]
      exact ray_mem_component_closure_of_free_germ E z.1 (q N)
        (startsInComponent_at_flight_prefix E z q T hz hq N hs) hf _
        (sub_nonneg.mpr (by exact_mod_cast htail))
    · have hbefore : t ≤ T N := le_of_lt (lt_of_not_ge htail)
      cases N with
      | zero => exact (htail (by simpa only [hT] using (zero_le : (0 : ℝ≥0) ≤ t))).elim
      | succ n =>
          obtain ⟨m, hm, hlo, hhi⟩ := find_covering_leg T hT t n hbefore
          have hmN : m < n + 1 := by omega
          rw [hl m hmN t hlo hhi]
          obtain ⟨i, hi⟩ := hs m hmN
          exact hleg m i (startsInComponent_at_flight_prefix E z q T hz hq m
            (fun k hk => hs k (by omega))) hi t hlo hhi
  · intro t
    obtain ⟨n, hn⟩ := hc t
    obtain ⟨m, hm, hlo, hhi⟩ := find_covering_leg T hT t n hn
    rw [hl m t hlo hhi]
    obtain ⟨i, hi⟩ := hs m
    exact hleg m i (startsInComponent_at_flight_prefix E z q T hz hq m
      (fun k _ => hs k)) hi t hlo hhi

#print axioms startsInComponent_at_flight_prefix
#print axioms find_covering_leg
#print axioms globalTrace_mem_component_closure

end Q32.Geometry.TraceComponent
