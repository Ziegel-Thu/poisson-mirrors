import BilliardBridgeCore

noncomputable section
open MeasureTheory
open scoped NNReal Classical

namespace Q32.Billiard

/-- Synchronizing physical first-contact flights with the fixed recursion
transfers the specification's time coverage to operational clock regularity. -/
theorem globalTrace_regular (E : MirrorEnvironment) (z : Phase)
    (X : ℝ≥0 → Plane) (hX : GlobalTrace E z X) : RegularInitial E z := by
  obtain ⟨hstart, q, T, hq, hT, htrace⟩ := hX
  refine ⟨hstart, ?_⟩
  rcases htrace with ⟨N, hflights, hfree, _, _⟩ | ⟨hflights, hcover, _⟩
  · have hN := BilliardBridgeCore.state_eq_of_flight_prefix E z hstart q T hq hT N hflights
    have hnext : state E z (N + 1) = ⟨T N, q N, .free⟩ := by
      rw [state, hN]
      exact BilliardBridgeCore.step_of_freeFrom E ⟨T N, q N, .live⟩ rfl hfree
    intro t
    exact ⟨N + 1, Or.inr (by rw [hnext])⟩
  · intro t
    obtain ⟨n, hn⟩ := hcover ⟨max t 0, le_max_right t 0⟩
    have hN := BilliardBridgeCore.state_eq_of_flight_prefix E z hstart q T hq hT
      (n + 1) (fun k _ => hflights k)
    refine ⟨n + 1, Or.inl ?_⟩
    rw [hN]
    exact (le_max_left t 0).trans (NNReal.coe_le_coe.mpr hn)

/-- Independent bridge: the fixed prefix-limit construction realizes the trace. -/
theorem position_realizes_globalTrace (E : MirrorEnvironment) (z : Phase)
    (hz : RegularInitial E z) :
    GlobalTrace E z (fun t : ℝ≥0 => position E z (t : ℝ)) := by
  refine ⟨hz.1, (fun n => (state E z n).pose), (fun n => (state E z n).clock),
    BilliardBridgeCore.state_zero_pose E z, BilliardBridgeCore.state_zero_clock E z, ?_⟩
  rcases BilliardBridgeCore.operational_schedule_of_regular E z hz with hfinite | hinfinite
  · obtain ⟨N, hflights, hfree, hlive⟩ := hfinite
    left
    refine ⟨N, hflights, hfree, ?_, ?_⟩
    · intro n _ t hlo hhi
      exact BilliardBridgeCore.position_on_state_leg E z n t hlo hhi
    · intro t ht
      exact BilliardBridgeCore.position_on_live_free_ray E z N t hlive hfree ht
  · obtain ⟨hflights, hcover⟩ := hinfinite
    right
    exact ⟨hflights, hcover, fun n t hlo hhi =>
      BilliardBridgeCore.position_on_state_leg E z n t hlo hhi⟩

/-- Independent bridge: relational physical existence versus operational clocks.
The forward direction uses the separately realized fixed position function. -/
theorem regular_iff_globalTrace (E : MirrorEnvironment) (z : Phase) :
    RegularInitial E z ↔ ∃ X : ℝ≥0 → Plane, GlobalTrace E z X := by
  constructor
  · intro hz
    exact ⟨_, position_realizes_globalTrace E z hz⟩
  · rintro ⟨X, hX⟩
    exact globalTrace_regular E z X hX

/- A finite cut means a free tail; `none` means infinitely many flights.  This
   is only a convenient repackaging of the two clauses in `GlobalTrace`. -/
private def traceActive : Option ℕ → ℕ → Prop
  | none, _ => True
  | some N, n => n < N

private structure TraceData (E : MirrorEnvironment) (z : Phase) (X : ℝ≥0 → Plane) where
  q : ℕ → Phase
  T : ℕ → ℝ≥0
  cut : Option ℕ
  q_zero : q 0 = z
  T_zero : T 0 = 0
  flight : ∀ n, traceActive cut n → ∃ i : E.Index,
    FlightStep E (q n) (q (n + 1)) ((T (n + 1) : ℝ) - (T n : ℝ)) i
  free : ∀ N, cut = some N → FreeFrom E (q N)
  leg : ∀ n, traceActive cut n → ∀ t : ℝ≥0, T n ≤ t → t ≤ T (n + 1) →
    X t = ray (q n) ((t : ℝ) - (T n : ℝ))
  tail : ∀ N, cut = some N → ∀ t : ℝ≥0, T N ≤ t →
    X t = ray (q N) ((t : ℝ) - (T N : ℝ))
  cover : ∀ t : ℝ≥0, (∃ n, traceActive cut n ∧ t ≤ T (n + 1)) ∨
    ∃ N, cut = some N ∧ T N ≤ t

private theorem traceData_of_globalTrace {E : MirrorEnvironment} {z : Phase}
    {X : ℝ≥0 → Plane} (h : GlobalTrace E z X) : Nonempty (TraceData E z X) := by
  obtain ⟨_, q, T, hq, hT, h⟩ := h
  rcases h with ⟨N, hs, hf, hl, ht⟩ | ⟨hs, hc, hl⟩
  · refine ⟨⟨q, T, some N, hq, hT, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simpa [traceActive] using hs
    · intro M hM
      cases hM
      exact hf
    · simpa [traceActive] using hl
    · intro M hM
      cases hM
      exact ht
    · intro t
      by_cases hle : t ≤ T N
      · cases N with
        | zero =>
            right
            exact ⟨0, rfl, by simp [hT]⟩
        | succ n =>
            left
            exact ⟨n, by simp [traceActive], hle⟩
      · right
        exact ⟨N, rfl, le_of_not_ge hle⟩
  · refine ⟨⟨q, T, none, hq, hT, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simpa [traceActive] using hs
    · simp
    · simpa [traceActive] using hl
    · simp
    · intro t
      obtain ⟨n, hn⟩ := hc t
      exact Or.inl ⟨n, trivial, hn⟩

/-- The first-contact time and the outgoing phase are forced by the incoming phase. -/
private theorem flightStep_deterministic {E : MirrorEnvironment} {p q q' : Phase}
    {τ σ : ℝ} {i j : E.Index} (h : FlightStep E p q τ i)
    (h' : FlightStep E p q' σ j) : τ = σ ∧ q = q' := by
  obtain ⟨hτ, hi, hq⟩ := h
  obtain ⟨hσ, hj, hq'⟩ := h'
  have htime : τ = σ := firstContact_unique hτ hσ
  subst σ
  have hij : i = j := ordinaryContact_unique hi hj
  subst j
  exact ⟨rfl, hq.trans hq'.symm⟩

private theorem free_not_flight {E : MirrorEnvironment} {p q : Phase} {τ : ℝ}
    {i : E.Index} (hf : FreeFrom E p) (hs : FlightStep E p q τ i) : False :=
  hf τ hs.1.1 hs.1.2.1

private theorem active_before {cut : Option ℕ} {m n : ℕ}
    (hn : traceActive cut n) (hm : m ≤ n) : traceActive cut m := by
  cases cut with
  | none => trivial
  | some N =>
      change n < N at hn
      change m < N
      omega

/-- Synchronize the entire common finite prefix, including its final clock. -/
private theorem trace_prefix_eq {E : MirrorEnvironment} {z : Phase}
    {X Y : ℝ≥0 → Plane} (a : TraceData E z X) (b : TraceData E z Y)
    (k : ℕ) (hk : ∀ n, n < k → traceActive a.cut n ∧ traceActive b.cut n) :
    a.q k = b.q k ∧ a.T k = b.T k := by
  induction k with
  | zero => exact ⟨a.q_zero.trans b.q_zero.symm, a.T_zero.trans b.T_zero.symm⟩
  | succ k ih =>
      have hp := ih (by intro n hn; exact hk n (by omega))
      obtain ⟨i, hi⟩ := a.flight k (hk k (by omega)).1
      obtain ⟨j, hj⟩ := b.flight k (hk k (by omega)).2
      rw [hp.1] at hi
      obtain ⟨hd, hq⟩ := flightStep_deterministic hi hj
      refine ⟨hq, ?_⟩
      apply Subtype.ext
      have hclock : (a.T k : ℝ) = (b.T k : ℝ) := congrArg Subtype.val hp.2
      rw [hclock] at hd
      exact sub_left_inj.mp hd

/-- A free terminal phase rules out any continuation of another trace there. -/
private theorem trace_no_step_after_free {E : MirrorEnvironment} {z : Phase}
    {X Y : ℝ≥0 → Plane} (a : TraceData E z X) (b : TraceData E z Y)
    {N : ℕ} (ha : a.cut = some N) (hb : traceActive b.cut N) : False := by
  have hp := trace_prefix_eq a b N (by
    intro n hn
    constructor
    · rw [ha]
      exact hn
    · exact active_before hb (by omega))
  obtain ⟨i, hi⟩ := b.flight N hb
  rw [← hp.1] at hi
  exact free_not_flight (a.free N ha) hi

/-- Finite/free and infinite/covered witnesses must have the same cut. -/
private theorem trace_cut_eq {E : MirrorEnvironment} {z : Phase}
    {X Y : ℝ≥0 → Plane} (a : TraceData E z X) (b : TraceData E z Y) :
    a.cut = b.cut := by
  cases ha : a.cut with
  | none =>
      cases hb : b.cut with
      | none => rfl
      | some N =>
          exact (trace_no_step_after_free b a hb (by rw [ha]; trivial)).elim
  | some N =>
      cases hb : b.cut with
      | none =>
          exact (trace_no_step_after_free a b ha (by rw [hb]; trivial)).elim
      | some M =>
          have hNM : N = M := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact trace_no_step_after_free a b ha (by rw [hb]; exact hlt)
            · exact trace_no_step_after_free b a hb (by rw [ha]; exact hgt)
          subst M
          rfl

/-- Coverage by some later clock contains a leg that actually contains the time. -/
private theorem trace_find_leg {E : MirrorEnvironment} {z : Phase}
    {X : ℝ≥0 → Plane} (a : TraceData E z X) (t : ℝ≥0) (n : ℕ)
    (ha : traceActive a.cut n) (ht : t ≤ a.T (n + 1)) :
    ∃ m, traceActive a.cut m ∧ a.T m ≤ t ∧ t ≤ a.T (m + 1) := by
  induction n with
  | zero =>
      exact ⟨0, ha, by simpa only [a.T_zero] using (zero_le : (0 : ℝ≥0) ≤ t), ht⟩
  | succ n ih =>
      by_cases h : t ≤ a.T (n + 1)
      · exact ih (active_before ha (by omega)) h
      · exact ⟨n + 1, ha, le_of_not_ge h, ht⟩

/-- Independent physical uniqueness, not an equality imposed by definition. -/
theorem globalTrace_unique (E : MirrorEnvironment) (z : Phase)
    (X Y : ℝ≥0 → Plane) (hX : GlobalTrace E z X) (hY : GlobalTrace E z Y) :
    X = Y := by
  obtain ⟨a⟩ := traceData_of_globalTrace hX
  obtain ⟨b⟩ := traceData_of_globalTrace hY
  have hc : a.cut = b.cut := trace_cut_eq a b
  funext t
  rcases a.cover t with ⟨n, han, htn⟩ | ⟨N, haN, htN⟩
  · obtain ⟨m, ham, hmt, htm⟩ := trace_find_leg a t n han htn
    have hbm : traceActive b.cut m := by rw [← hc]; exact ham
    have hp := trace_prefix_eq a b m (by
      intro k hk
      have h : traceActive a.cut k := active_before ham (by omega)
      exact ⟨h, by rw [← hc]; exact h⟩)
    have hpnext := trace_prefix_eq a b (m + 1) (by
      intro k hk
      have h : traceActive a.cut k := active_before ham (by omega)
      exact ⟨h, by rw [← hc]; exact h⟩)
    have hbmt : b.T m ≤ t := by rw [← hp.2]; exact hmt
    have htbm : t ≤ b.T (m + 1) := by rw [← hpnext.2]; exact htm
    calc
      X t = ray (a.q m) ((t : ℝ) - (a.T m : ℝ)) := a.leg m ham t hmt htm
      _ = ray (b.q m) ((t : ℝ) - (b.T m : ℝ)) := by rw [hp.1, hp.2]
      _ = Y t := (b.leg m hbm t hbmt htbm).symm
  · have hbN : b.cut = some N := hc.symm.trans haN
    have hp := trace_prefix_eq a b N (by
      intro n hn
      constructor
      · rw [haN]
        exact hn
      · rw [hbN]
        exact hn)
    have htb : b.T N ≤ t := by rw [← hp.2]; exact htN
    calc
      X t = ray (a.q N) ((t : ℝ) - (a.T N : ℝ)) := a.tail N haN t htN
      _ = ray (b.q N) ((t : ℝ) - (b.T N : ℝ)) := by rw [hp.1, hp.2]
      _ = Y t := (b.tail N hbN t htb).symm

#print axioms Q32.Billiard.globalTrace_regular
#print axioms Q32.Billiard.position_realizes_globalTrace
#print axioms Q32.Billiard.regular_iff_globalTrace
#print axioms Q32.Billiard.globalTrace_unique

end Q32.Billiard
