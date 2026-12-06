import BilliardBridgeCore

/-!
# Countable criteria for the fixed billiard recursion

On the original clock-covering regular set, unbounded positive-time range
is equivalent to either a genuine free ray or unbounded stored collision
positions. This does not change the technical all-time position definition.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical NNReal Topology

namespace Q32.Billiard
open Q32.BilliardBridgeCore

theorem regularInitial_iff_nat_coverage (E : MirrorEnvironment) (z : Phase) :
    RegularInitial E z ↔ z.1 ∈ E.vacant ∧ ∀ N : ℕ, ∃ n : ℕ,
      (N : ℝ) ≤ (state E z n).clock ∨ (state E z n).status = .free := by
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨hz, fun N => h N⟩
  · rintro ⟨hz, h⟩
    refine ⟨hz, fun T => ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt T
    obtain ⟨n, hn | hn⟩ := h N
    · exact ⟨n, Or.inl (le_trans hN.le hn)⟩
    · exact ⟨n, Or.inr hn⟩

theorem position_at_state_clock (E : MirrorEnvironment) (z : Phase) (n : ℕ) :
    position E z (state E z n).clock = (state E z n).pose.1 := by
  exact (position_eq_prefix_of_le_clock E z n ((state E z n).clock : ℝ)
    (state E z n).clock.property le_rfl).trans (prefixPosition_at_clock E z n)

/-- A stored free state follows a genuine infinite ray. -/
theorem escapes_of_free_state (E : MirrorEnvironment) (z : Phase) (n : ℕ)
    (hn : (state E z n).status = .free) : Escapes (position E z) := by
  intro R
  let s := state E z n
  let d : ℝ := (R : ℝ) + ‖s.pose.1‖ + 1
  have hd : 0 ≤ d := by dsimp [d]; positivity
  let t : ℝ≥0 := s.clock + ⟨d, hd⟩
  have ht : s.clock ≤ t := by dsimp [t]; exact le_add_of_nonneg_right (by positivity)
  refine ⟨t, t.property, ?_⟩
  rw [position_on_free_ray E z n t hn ht]
  have htime : (t : ℝ) - (s.clock : ℝ) = d := by
    change (s.clock : ℝ) + d - (s.clock : ℝ) = d
    ring
  change (R : ℝ) < ‖ray s.pose ((t : ℝ) - (s.clock : ℝ))‖
  rw [htime]
  have hnorm : d ≤ ‖s.pose.1 + d • velocity s.pose.2‖ + ‖s.pose.1‖ := by
    calc
      d = ‖d • velocity s.pose.2‖ := by
        simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
      _ = ‖(s.pose.1 + d • velocity s.pose.2) - s.pose.1‖ := by congr 1; abel
      _ ≤ ‖s.pose.1 + d • velocity s.pose.2‖ + ‖s.pose.1‖ := norm_sub_le _ _
  change (R : ℝ) < ‖s.pose.1 + d • velocity s.pose.2‖
  have hdDef : d = (R : ℝ) + ‖s.pose.1‖ + 1 := rfl
  linarith

theorem ray_norm_le_between (p : Phase) {T t R : ℝ} (hT : 0 < T)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : ‖p.1‖ ≤ R) (hq : ‖ray p T‖ ≤ R) :
    ‖ray p t‖ ≤ R := by
  have hl : t / T ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht hT.le, (div_le_one hT).mpr htT⟩
  have heq : AffineMap.lineMap p.1 (ray p T) (t / T) = ray p t := by
    rw [AffineMap.lineMap_apply_module]
    simp only [ray, smul_add, smul_smul]
    rw [div_mul_cancel₀ t hT.ne']
    rw [← add_assoc, ← add_smul, sub_add_cancel, one_smul]
  have hmem := (convex_closedBall (0 : Plane) R).segment_subset
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hp)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hq)
    (lineMap_mem_segment (𝕜 := ℝ) p.1 (ray p T) hl)
  rw [heq] at hmem
  simpa only [Metric.mem_closedBall, dist_zero_right] using hmem

/-- Between stored states a finite prefix remains in the convex hull of its
endpoints; non-free technical tails are stationary at the last endpoint. -/
theorem prefix_norm_le_of_state_bound (E : MirrorEnvironment) (z : Phase) (R : ℝ)
    (hfree : ∀ n : ℕ, (state E z n).status ≠ .free)
    (hb : ∀ n : ℕ, ‖(state E z n).pose.1‖ ≤ R) :
    ∀ n : ℕ, ∀ t : ℝ, ‖prefixPosition E z n t‖ ≤ R := by
  intro n
  induction n with
  | zero =>
      intro t
      simpa only [prefixPosition, state_zero_pose] using hb 0
  | succ n ih =>
      intro t
      simp only [prefixPosition, hfree n, hfree (n + 1), or_self, ite_false]
      split_ifs with hback hbefore
      · exact ih t
      · have hlo : ((state E z n).clock : ℝ) < t := lt_of_not_ge hback
        have hT : 0 < ((state E z (n + 1)).clock : ℝ) - (state E z n).clock := by
          linarith
        have hpose : (state E z (n + 1)).pose.1 = ray (state E z n).pose
            (((state E z (n + 1)).clock : ℝ) - (state E z n).clock) :=
          step_pose_eq_ray E (state E z n)
        apply ray_norm_le_between (state E z n).pose hT (by linarith)
          (by linarith) (hb n)
        rw [← hpose]
        exact hb (n + 1)
      · exact hb (n + 1)

theorem boundedForward_of_state_bound (E : MirrorEnvironment) (z : Phase)
    (hreg : RegularInitial E z) (R : ℝ)
    (hfree : ∀ n : ℕ, (state E z n).status ≠ .free)
    (hb : ∀ n : ℕ, ‖(state E z n).pose.1‖ ≤ R) :
    BoundedForward (position E z) := by
  refine ⟨R, fun t ht => ?_⟩
  obtain ⟨n, hn | hn⟩ := hreg.2 t
  · rw [position_eq_prefix_of_le_clock E z n t ht hn]
    exact prefix_norm_le_of_state_bound E z R hfree hb n t
  · exact (hfree n hn).elim

/-- Exact countable event for the original positive-time escape predicate. -/
theorem trueEscape_iff_countable (E : MirrorEnvironment) (z : Phase) :
    TrueEscape E z ↔ RegularInitial E z ∧
      ((∃ n : ℕ, (state E z n).status = .free) ∨
        ∀ R : ℕ, ∃ n : ℕ, (R : ℝ) < ‖(state E z n).pose.1‖) := by
  constructor
  · rintro ⟨hr, he⟩
    refine ⟨hr, ?_⟩
    by_cases hf : ∃ n : ℕ, (state E z n).status = .free
    · exact Or.inl hf
    · right
      intro R
      by_contra hb
      have hfree : ∀ n : ℕ, (state E z n).status ≠ .free := by
        simpa only [not_exists] using hf
      have hbound : ∀ n : ℕ, ‖(state E z n).pose.1‖ ≤ (R : ℝ) := by
        simpa only [not_exists, not_lt] using hb
      exact (escapes_iff_not_boundedForward _).mp he
        (boundedForward_of_state_bound E z hr R hfree hbound)
  · rintro ⟨hr, hf | hb⟩
    · obtain ⟨n, hn⟩ := hf
      exact ⟨hr, escapes_of_free_state E z n hn⟩
    · refine ⟨hr, fun R => ?_⟩
      obtain ⟨n, hn⟩ := hb R
      refine ⟨(state E z n).clock, (state E z n).clock.property, ?_⟩
      simpa only [position_at_state_clock] using hn

#print axioms Q32.Billiard.trueEscape_iff_countable
#print axioms Q32.Billiard.regularInitial_iff_nat_coverage

end Q32.Billiard
