import BilliardMeasurable

/-!
Operational lemmas for the fixed billiard recursion.  These only inspect
`state`, finite prefixes and their defined limit.  They use no geometric
escape, truncation, local-trace or configuration-event theorem.
-/
noncomputable section
open Filter
open scoped NNReal Topology Classical

namespace Q32.BilliardBridgeCore
open Billiard

theorem state_zero_pose (E : MirrorEnvironment) (z : Phase) :
    (state E z 0).pose = z := by
  by_cases hz : z.1 ∈ E.vacant <;> simp [state, initialState, hz]

theorem state_zero_clock (E : MirrorEnvironment) (z : Phase) :
    (state E z 0).clock = 0 := by
  by_cases hz : z.1 ∈ E.vacant <;> simp [state, initialState, hz]

theorem state_zero_live (E : MirrorEnvironment) (z : Phase) (hz : z.1 ∈ E.vacant) :
    (state E z 0).status = .live := by
  simp [state, initialState, hz]

theorem step_clock_le (E : MirrorEnvironment) (s : FlightState) :
    s.clock ≤ (step E s).clock := by
  cases hs : s.status with
  | live =>
      simp only [step, hs]
      split_ifs <;> simp
  | free => simp [step, hs]
  | singular => simp [step, hs]
  | invalid => simp [step, hs]

theorem step_pose_eq_ray (E : MirrorEnvironment) (s : FlightState) :
    (step E s).pose.1 = ray s.pose
      (((step E s).clock : ℝ) - (s.clock : ℝ)) := by
  cases hs : s.status with
  | live =>
      by_cases hfirst : ∃ τ : ℝ, FirstContact E s.pose τ
      · by_cases hord : ∃ i : E.Index,
          OrdinaryContact E (ray s.pose (Classical.choose hfirst)) s.pose.2 i
        · simp only [step, hs, dif_pos hfirst, dif_pos hord]
          change ray s.pose (Classical.choose hfirst) = ray s.pose
            (((s.clock : ℝ) + Classical.choose hfirst) - (s.clock : ℝ))
          rw [add_sub_cancel_left]
        · simp only [step, hs, dif_pos hfirst, dif_neg hord]
          change ray s.pose (Classical.choose hfirst) = ray s.pose
            (((s.clock : ℝ) + Classical.choose hfirst) - (s.clock : ℝ))
          rw [add_sub_cancel_left]
      · by_cases hf : FreeFrom E s.pose <;> simp [step, hs, hfirst, hf, ray]
  | free => simp [step, hs, ray]
  | singular => simp [step, hs, ray]
  | invalid => simp [step, hs, ray]

theorem step_of_not_live (E : MirrorEnvironment) (s : FlightState)
    (hs : s.status ≠ .live) : step E s = s := by
  cases h : s.status <;> simp_all [step]

theorem step_of_freeFrom (E : MirrorEnvironment) (s : FlightState)
    (hs : s.status = .live) (hf : FreeFrom E s.pose) :
    step E s = ⟨s.clock, s.pose, .free⟩ := by
  apply step_live_free E s hs
  · rintro ⟨τ, hτ⟩
    exact hf τ hτ.1 hτ.2.1
  · exact hf

theorem step_live_free_data (E : MirrorEnvironment) (s : FlightState)
    (hs : s.status = .live) (hn : (step E s).status = .free) :
    FreeFrom E s.pose ∧ (step E s).clock = s.clock ∧ (step E s).pose = s.pose := by
  by_cases hfirst : ∃ τ : ℝ, FirstContact E s.pose τ
  · by_cases hord : ∃ i : E.Index,
        OrdinaryContact E (ray s.pose (Classical.choose hfirst)) s.pose.2 i
    · simp only [step, hs, dif_pos hfirst, dif_pos hord] at hn
      cases hn
    · simp only [step, hs, dif_pos hfirst, dif_neg hord] at hn
      cases hn
  · by_cases hf : FreeFrom E s.pose
    · exact ⟨hf, by simp [step_of_freeFrom E s hs hf],
        by simp [step_of_freeFrom E s hs hf]⟩
    · simp only [step, hs, dif_neg hfirst, if_neg hf] at hn
      cases hn

theorem step_live_live_flight (E : MirrorEnvironment) (s : FlightState)
    (hs : s.status = .live) (hn : (step E s).status = .live) :
    ∃ i : E.Index, FlightStep E s.pose (step E s).pose
      (((step E s).clock : ℝ) - (s.clock : ℝ)) i := by
  by_cases hfirst : ∃ τ : ℝ, FirstContact E s.pose τ
  · by_cases hord : ∃ i : E.Index,
        OrdinaryContact E (ray s.pose (Classical.choose hfirst)) s.pose.2 i
    · refine ⟨Classical.choose hord, ?_⟩
      simp only [step, hs, dif_pos hfirst, dif_pos hord]
      change FlightStep E s.pose
          (ray s.pose (Classical.choose hfirst),
            reflect (E.mirror (Classical.choose hord)).inclination s.pose.2)
          (((s.clock : ℝ) + Classical.choose hfirst) - (s.clock : ℝ))
          (Classical.choose hord)
      rw [add_sub_cancel_left]
      exact ⟨Classical.choose_spec hfirst, Classical.choose_spec hord, rfl⟩
    · simp only [step, hs, dif_pos hfirst, dif_neg hord] at hn
      cases hn
  · by_cases hf : FreeFrom E s.pose
    · simp only [step, hs, dif_neg hfirst, if_pos hf] at hn
      cases hn
    · simp only [step, hs, dif_neg hfirst, if_neg hf] at hn
      cases hn

theorem step_of_flight (E : MirrorEnvironment) (s : FlightState)
    (hs : s.status = .live) (q : Phase) (τ : ℝ) (i : E.Index)
    (h : FlightStep E s.pose q τ i) :
    step E s = ⟨s.clock + ⟨τ, h.1.1.le⟩, q, .live⟩ := by
  obtain ⟨hcontact, hordinary, rfl⟩ := h
  have hfirst : ∃ t : ℝ, FirstContact E s.pose t := ⟨τ, hcontact⟩
  have htime : Classical.choose hfirst = τ :=
    firstContact_unique (Classical.choose_spec hfirst) hcontact
  have hord : ∃ j : E.Index, OrdinaryContact E (ray s.pose τ) s.pose.2 j :=
    ⟨i, hordinary⟩
  have hindex : Classical.choose hord = i :=
    ordinaryContact_unique (Classical.choose_spec hord) hordinary
  simp only [step, hs, dif_pos hfirst, htime, dif_pos hord, hindex]

theorem state_clock_monotone (E : MirrorEnvironment) (z : Phase) :
    Monotone (fun n => (state E z n).clock) := by
  exact monotone_nat_of_le_succ (fun n => step_clock_le E (state E z n))

theorem state_stable_of_not_live (E : MirrorEnvironment) (z : Phase) (n : ℕ)
    (hn : (state E z n).status ≠ .live) (m : ℕ) (hnm : n ≤ m) :
    state E z m = state E z n := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
      rw [state, ih, step_of_not_live E (state E z n) hn]

theorem regular_state_live_or_free (E : MirrorEnvironment) (z : Phase)
    (hz : RegularInitial E z) (n : ℕ) :
    (state E z n).status = .live ∨ (state E z n).status = .free := by
  by_cases hlive : (state E z n).status = .live
  · exact Or.inl hlive
  by_cases hfree : (state E z n).status = .free
  · exact Or.inr hfree
  exfalso
  obtain ⟨m, hm | hm⟩ := hz.2 (((state E z n).clock : ℝ) + 1)
  · by_cases hmn : m ≤ n
    · have hle : ((state E z m).clock : ℝ) ≤ (state E z n).clock :=
        (NNReal.coe_le_coe).mpr (state_clock_monotone E z hmn)
      linarith
    · rw [state_stable_of_not_live E z n hlive m (le_of_not_ge hmn)] at hm
      linarith
  · by_cases hnm : n ≤ m
    · rw [state_stable_of_not_live E z n hlive m hnm] at hm
      exact hfree hm
    · have hmlive : (state E z m).status ≠ .live := by rw [hm]; decide
      rw [state_stable_of_not_live E z m hmlive n (le_of_not_ge hnm)] at hfree
      exact hfree hm

/-- A schedule for the actual stored states, without any asserted position
realization: finitely many flights and a free ray, or covered infinite flights. -/
def OperationalSchedule (E : MirrorEnvironment) (z : Phase) : Prop :=
  (∃ N : ℕ,
    (∀ n, n < N → ∃ i : E.Index,
      FlightStep E (state E z n).pose (state E z (n + 1)).pose
        (((state E z (n + 1)).clock : ℝ) - ((state E z n).clock : ℝ)) i) ∧
    FreeFrom E (state E z N).pose ∧ (state E z N).status = .live) ∨
  ((∀ n, ∃ i : E.Index,
      FlightStep E (state E z n).pose (state E z (n + 1)).pose
        (((state E z (n + 1)).clock : ℝ) - ((state E z n).clock : ℝ)) i) ∧
    ∀ t : ℝ≥0, ∃ n, t ≤ (state E z (n + 1)).clock)

/-- Clock coverage rules out an absorbing failure and yields precisely the
finite/free or infinite-flight alternatives of the physical specification. -/
theorem operational_schedule_of_regular (E : MirrorEnvironment) (z : Phase)
    (hz : RegularInitial E z) : OperationalSchedule E z := by
  by_cases hfree : ∃ n, (state E z (n + 1)).status = .free
  · let N := Nat.find hfree
    have hnonfree (n : ℕ) (hn : n ≤ N) : (state E z n).status ≠ .free := by
      cases n with
      | zero => rw [state_zero_live E z hz.1]; decide
      | succ n =>
          exact Nat.find_min hfree (show n < Nat.find hfree by omega)
    have hlive (n : ℕ) (hn : n ≤ N) : (state E z n).status = .live :=
      (regular_state_live_or_free E z hz n).resolve_right (hnonfree n hn)
    have hnfree : (step E (state E z N)).status = .free := Nat.find_spec hfree
    left
    refine ⟨N, ?_, (step_live_free_data E (state E z N) (hlive N le_rfl) hnfree).1,
      hlive N le_rfl⟩
    intro n hn
    exact step_live_live_flight E (state E z n) (hlive n (by omega))
      (hlive (n + 1) (by omega))
  · have hlive (n : ℕ) : (state E z n).status = .live := by
      apply (regular_state_live_or_free E z hz n).resolve_right
      intro hn
      cases n with
      | zero =>
          rw [state_zero_live E z hz.1] at hn
          cases hn
      | succ n => exact hfree ⟨n, hn⟩
    right
    constructor
    · intro n
      exact step_live_live_flight E (state E z n) (hlive n) (hlive (n + 1))
    · intro t
      obtain ⟨n, hn | hn⟩ := hz.2 (t : ℝ)
      · refine ⟨n, ?_⟩
        exact (NNReal.coe_le_coe.mp hn).trans
          (state_clock_monotone E z (Nat.le_succ n))
      · rw [hlive n] at hn
        cases hn

theorem prefixPosition_stable_of_le_clock (E : MirrorEnvironment) (z : Phase)
    (n : ℕ) (t : ℝ) (ht : t ≤ (state E z n).clock) (m : ℕ) (hnm : n ≤ m) :
    prefixPosition E z m t = prefixPosition E z n t := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
      have htm : t ≤ (state E z m).clock := ht.trans
        (NNReal.coe_le_coe.mpr (state_clock_monotone E z hnm))
      simpa only [prefixPosition, if_pos htm] using ih

theorem prefixPosition_at_clock (E : MirrorEnvironment) (z : Phase) (n : ℕ) :
    prefixPosition E z n ((state E z n).clock : ℝ) = (state E z n).pose.1 := by
  induction n with
  | zero => simp only [prefixPosition, state_zero_pose]
  | succ n ih =>
      have hclock : ((state E z n).clock : ℝ) ≤ (state E z (n + 1)).clock :=
        NNReal.coe_le_coe.mpr (state_clock_monotone E z (Nat.le_succ n))
      have hpose : (state E z (n + 1)).pose.1 = ray (state E z n).pose
          (((state E z (n + 1)).clock : ℝ) - ((state E z n).clock : ℝ)) :=
        step_pose_eq_ray E (state E z n)
      by_cases hback : ((state E z (n + 1)).clock : ℝ) ≤ (state E z n).clock
      · have hc : ((state E z (n + 1)).clock : ℝ) = (state E z n).clock :=
          le_antisymm hback hclock
        have hp : (state E z (n + 1)).pose.1 = (state E z n).pose.1 := by
          simpa only [hc, sub_self, ray, zero_smul, add_zero] using hpose
        simp only [prefixPosition, if_pos hback]
        rw [hc, ih]
        exact hp.symm
      · simpa only [prefixPosition, if_neg hback, le_refl, ite_true, ite_self] using hpose.symm

theorem prefixPosition_on_leg (E : MirrorEnvironment) (z : Phase) (n : ℕ) (t : ℝ)
    (hlo : ((state E z n).clock : ℝ) ≤ t)
    (hhi : t ≤ (state E z (n + 1)).clock) :
    prefixPosition E z (n + 1) t = ray (state E z n).pose
      (t - ((state E z n).clock : ℝ)) := by
  by_cases ht : t ≤ (state E z n).clock
  · have heq : t = (state E z n).clock := le_antisymm ht hlo
    simp only [prefixPosition, if_pos ht]
    simpa only [heq, sub_self, ray, zero_smul, add_zero] using prefixPosition_at_clock E z n
  · simp only [prefixPosition, if_neg ht, if_pos hhi, ite_self]

theorem position_of_eventually_constant (E : MirrorEnvironment) (z : Phase)
    (t : ℝ) (ht : 0 ≤ t) (x : Plane)
    (heq : ∀ᶠ n : ℕ in atTop, prefixPosition E z n t = x) :
    position E z t = x := by
  have hlim : Tendsto (fun n : ℕ => prefixPosition E z n t) atTop (𝓝 x) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).congr'
      (heq.mono fun _ h => h.symm)
  have hex : ∃ y : Plane, Tendsto (fun n : ℕ => prefixPosition E z n t) atTop (𝓝 y) :=
    ⟨x, hlim⟩
  rw [position, if_neg (not_lt.mpr ht), dif_pos hex]
  exact tendsto_nhds_unique (Classical.choose_spec hex) hlim

theorem position_eq_prefix_of_le_clock (E : MirrorEnvironment) (z : Phase)
    (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ (state E z n).clock) :
    position E z t = prefixPosition E z n t := by
  apply position_of_eventually_constant E z t ht0
  exact eventually_atTop.2 ⟨n, fun m hnm =>
    prefixPosition_stable_of_le_clock E z n t ht m hnm⟩

/-- Prefixes eventually stabilize on every interval already covered by a
stored clock.  Their specified limit therefore agrees with that flight. -/
theorem position_on_state_leg (E : MirrorEnvironment) (z : Phase) (n : ℕ)
    (t : ℝ≥0) (hlo : (state E z n).clock ≤ t)
    (hhi : t ≤ (state E z (n + 1)).clock) :
    position E z (t : ℝ) = ray (state E z n).pose
      ((t : ℝ) - ((state E z n).clock : ℝ)) := by
  rw [position_eq_prefix_of_le_clock E z (n + 1) (t : ℝ) t.property
    (NNReal.coe_le_coe.mpr hhi)]
  exact prefixPosition_on_leg E z n (t : ℝ)
    (NNReal.coe_le_coe.mpr hlo) (NNReal.coe_le_coe.mpr hhi)

theorem prefixPosition_on_free_ray (E : MirrorEnvironment) (z : Phase) (n : ℕ)
    (t : ℝ) (hs : (state E z n).status = .free)
    (ht : ((state E z n).clock : ℝ) ≤ t) :
    prefixPosition E z (n + 1) t = ray (state E z n).pose
      (t - ((state E z n).clock : ℝ)) := by
  by_cases hback : t ≤ (state E z n).clock
  · have heq : t = (state E z n).clock := le_antisymm hback ht
    simp only [prefixPosition, if_pos hback]
    simpa only [heq, sub_self, ray, zero_smul, add_zero] using prefixPosition_at_clock E z n
  · exact prefixPosition_of_free E z n t hs (lt_of_not_ge hback)

theorem position_on_free_ray (E : MirrorEnvironment) (z : Phase) (n : ℕ)
    (t : ℝ≥0) (hs : (state E z n).status = .free)
    (ht : (state E z n).clock ≤ t) :
    position E z (t : ℝ) = ray (state E z n).pose
      ((t : ℝ) - ((state E z n).clock : ℝ)) := by
  apply position_of_eventually_constant E z (t : ℝ) t.property
  refine eventually_atTop.2 ⟨n + 1, ?_⟩
  intro m hm
  cases m with
  | zero => omega
  | succ m =>
      have hnm : n ≤ m := by omega
      have heq := state_stable_of_not_live E z n (by rw [hs]; decide) m hnm
      have hmfree : (state E z m).status = .free := by rw [heq]; exact hs
      have hmt : ((state E z m).clock : ℝ) ≤ t := by
        rw [heq]
        exact NNReal.coe_le_coe.mpr ht
      simpa only [heq] using prefixPosition_on_free_ray E z m (t : ℝ) hmfree hmt

/-- A genuine free live state produces an absorbing stored free marker, whose
prefixes all follow the full infinite ray after its clock. -/
theorem position_on_live_free_ray (E : MirrorEnvironment) (z : Phase) (n : ℕ)
    (t : ℝ≥0) (hlive : (state E z n).status = .live)
    (hfree : FreeFrom E (state E z n).pose) (ht : (state E z n).clock ≤ t) :
    position E z (t : ℝ) = ray (state E z n).pose
      ((t : ℝ) - ((state E z n).clock : ℝ)) := by
  have hn : state E z (n + 1) = ⟨(state E z n).clock, (state E z n).pose, .free⟩ :=
    step_of_freeFrom E (state E z n) hlive hfree
  have hnf : (state E z (n + 1)).status = .free := congrArg FlightState.status hn
  have hnc : (state E z (n + 1)).clock = (state E z n).clock := by rw [hn]
  have hnp : (state E z (n + 1)).pose = (state E z n).pose := by rw [hn]
  have hp := position_on_free_ray E z (n + 1) t hnf (by rw [hnc]; exact ht)
  simpa only [hnc, hnp] using hp

theorem step_of_clocked_flight (E : MirrorEnvironment) (T T' : ℝ≥0)
    (p q : Phase) (i : E.Index)
    (h : FlightStep E p q ((T' : ℝ) - (T : ℝ)) i) :
    step E ⟨T, p, .live⟩ = ⟨T', q, .live⟩ := by
  have hs := step_of_flight E ⟨T, p, .live⟩ rfl q ((T' : ℝ) - (T : ℝ)) i h
  have hc : T + ⟨(T' : ℝ) - (T : ℝ), h.1.1.le⟩ = T' := by
    apply Subtype.ext
    change (T : ℝ) + ((T' : ℝ) - (T : ℝ)) = (T' : ℝ)
    ring
  simpa only [hc] using hs

/-- Every finite physical first-contact word is exactly the corresponding
prefix of the deterministic recursive state sequence. -/
theorem state_eq_of_flight_prefix (E : MirrorEnvironment) (z : Phase)
    (hz : z.1 ∈ E.vacant) (q : ℕ → Phase) (T : ℕ → ℝ≥0)
    (hq : q 0 = z) (hT : T 0 = 0) (n : ℕ)
    (hflight : ∀ k, k < n → ∃ i : E.Index,
      FlightStep E (q k) (q (k + 1)) ((T (k + 1) : ℝ) - (T k : ℝ)) i) :
    state E z n = ⟨T n, q n, .live⟩ := by
  induction n with
  | zero => simp only [state, initialState, if_pos hz, hq, hT]
  | succ n ih =>
      have hprev := ih (by intro k hk; exact hflight k (by omega))
      obtain ⟨i, hi⟩ := hflight n (by omega)
      rw [state, hprev]
      exact step_of_clocked_flight E (T n) (T (n + 1)) (q n) (q (n + 1)) i hi

#print axioms Q32.BilliardBridgeCore.operational_schedule_of_regular
#print axioms Q32.BilliardBridgeCore.position_on_state_leg
#print axioms Q32.BilliardBridgeCore.position_on_live_free_ray
#print axioms Q32.BilliardBridgeCore.state_eq_of_flight_prefix

end Q32.BilliardBridgeCore
