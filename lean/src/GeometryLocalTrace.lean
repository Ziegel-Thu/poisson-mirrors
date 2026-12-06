import GeometryWholeSegments
import BilliardBridge

/-!
# Physical traces and whole-segment truncation

The two local geometric interfaces used by the deterministic locally finite
escape theorem. The existence direction compares the actual recursions in one
large truncation and calls the independent operational/physical bridge. In the
restriction direction the very same path, phases, and clocks are retained; only
the indices of its ordinary collision mirrors are restricted.
-/

noncomputable section
open Set MeasureTheory
open scoped NNReal Classical

namespace Q32.Geometry

namespace TraceLocality

/-- One fixed recursive transition increases the possible displacement by at
most its increase in physical time. Absorbing and free markers keep their pose. -/
theorem step_position_bound
    (E : MirrorEnvironment) (s : Billiard.FlightState) (A : ℝ)
    (hb : ‖s.pose.1‖ ≤ A + (s.clock : ℝ)) :
    ‖(Billiard.step E s).pose.1‖ ≤ A + ((Billiard.step E s).clock : ℝ) := by
  cases hs : s.status with
  | live =>
      by_cases hfirst : ∃ τ : ℝ, Billiard.FirstContact E s.pose τ
      · have hτ : 0 < Classical.choose hfirst := (Classical.choose_spec hfirst).1
        have hray : ‖Billiard.ray s.pose (Classical.choose hfirst)‖ ≤
            ‖s.pose.1‖ + Classical.choose hfirst := by
          unfold Billiard.ray
          calc
            _ ≤ ‖s.pose.1‖ + ‖Classical.choose hfirst • Billiard.velocity s.pose.2‖ :=
              norm_add_le _ _
            _ = _ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ, Billiard.norm_velocity, mul_one]
        have hbound : ‖Billiard.ray s.pose (Classical.choose hfirst)‖ ≤
            A + ((s.clock + ⟨Classical.choose hfirst, hτ.le⟩ : ℝ≥0) : ℝ) := by
          change ‖Billiard.ray s.pose (Classical.choose hfirst)‖ ≤
            A + ((s.clock : ℝ) + Classical.choose hfirst)
          linarith
        by_cases hord : ∃ i : E.Index,
            Billiard.OrdinaryContact E (Billiard.ray s.pose (Classical.choose hfirst))
              s.pose.2 i
        · simpa only [Billiard.step, hs, dif_pos hfirst, dif_pos hord] using hbound
        · simpa only [Billiard.step, hs, dif_pos hfirst, dif_neg hord] using hbound
      · by_cases hfree : Billiard.FreeFrom E s.pose
        · simpa only [Billiard.step, hs, dif_neg hfirst, if_pos hfree] using hb
        · simpa only [Billiard.step, hs, dif_neg hfirst, if_neg hfree] using hb
  | free => simpa only [Billiard.step, hs] using hb
  | singular => simpa only [Billiard.step, hs] using hb
  | invalid => simpa only [Billiard.step, hs] using hb

/-- Every stored pose obeys the unit-speed position bound. This includes the
technical absorbing states and requires no regularity or escape hypothesis. -/
theorem state_position_bound (E : MirrorEnvironment) (z : Phase) (n : ℕ) :
    ‖(Billiard.state E z n).pose.1‖ ≤
      ‖z.1‖ + ((Billiard.state E z n).clock : ℝ) := by
  induction n with
  | zero =>
      by_cases hz : z.1 ∈ E.vacant <;> simp [Billiard.state, Billiard.initialState, hz]
  | succ n ih => exact step_position_bound E (Billiard.state E z n) ‖z.1‖ ih

/-- A genuine first contact in the truncation ball is still the first contact
after whole-segment deletion. -/
theorem firstContact_truncated
    (E : MirrorEnvironment) (R : ℝ) (p : Phase) (τ : ℝ)
    (hfirst : Billiard.FirstContact E p τ) (hhit : ‖Billiard.ray p τ‖ ≤ R) :
    Billiard.FirstContact (E.wholeSegmentTruncation R) p τ := by
  refine ⟨hfirst.1, ?_, ?_⟩
  · have hball : Billiard.ray p τ ∈ Metric.closedBall (0 : Plane) R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hhit
    have hmem : Billiard.ray p τ ∈
        (E.wholeSegmentTruncation R).mirrors ∩ Metric.closedBall (0 : Plane) R := by
      rw [E.wholeSegmentTruncation_mirrors_inter_closedBall R]
      exact ⟨hfirst.2.1, hball⟩
    exact hmem.1
  · intro t ht htτ hm
    exact hfirst.2.2 t ht htτ (E.wholeSegmentTruncation_mirrors_subset R hm)

/-- An ordinary contact lies on its selected entire segment. -/
theorem ordinaryContact_carrier
    (E : MirrorEnvironment) (x : Plane) (α : Direction) (i : E.Index)
    (hi : Billiard.OrdinaryContact E x α i) : x ∈ (E.mirror i).carrier := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (E.mirror i).inclination
  have hinterior := hi.1
  rw [(E.mirror i).relativeInterior_of_angle θ hθ] at hinterior
  rw [(E.mirror i).carrier_of_angle θ hθ]
  exact (openSegment_subset_segment ℝ _ _) hinterior

/-- At a point of the truncation ball every incident mirror is retained, so
being ordinary in the truncation really implies being ordinary in the full family. -/
theorem ordinaryContact_of_truncation
    (E : MirrorEnvironment) (R : ℝ) (x : Plane) (α : Direction)
    (hx : ‖x‖ ≤ R) (j : (E.wholeSegmentTruncation R).Index)
    (hj : Billiard.OrdinaryContact (E.wholeSegmentTruncation R) x α j) :
    Billiard.OrdinaryContact E x α j.1 := by
  refine ⟨hj.1, ?_, hj.2.2⟩
  intro i hij hmem
  have hi : i ∈ E.wholeSegmentIndices R := by
    refine ⟨x, hmem, ?_⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hne : (⟨i, hi⟩ : (E.wholeSegmentTruncation R).Index) ≠ j := by
    intro heq
    exact hij (congrArg Subtype.val heq)
  exact hj.2.1 ⟨i, hi⟩ hne hmem

/-- An ordinary contact is still ordinary when its selected mirror is retained. -/
theorem ordinaryContact_to_truncation
    (E : MirrorEnvironment) (R : ℝ) (x : Plane) (α : Direction)
    (i : E.Index) (hi : i ∈ E.wholeSegmentIndices R)
    (hord : Billiard.OrdinaryContact E x α i) :
    Billiard.OrdinaryContact (E.wholeSegmentTruncation R) x α ⟨i, hi⟩ := by
  refine ⟨hord.1, ?_, hord.2.2⟩
  intro j hji
  exact hord.2.1 j.1 (fun heq => hji (Subtype.ext heq))

theorem step_wholeSegmentTruncation_of_firstContact
    (E : MirrorEnvironment) (R : ℝ) (s : Billiard.FlightState)
    (hs : s.status = .live) (τ : ℝ) (hfirst : Billiard.FirstContact E s.pose τ)
    (hhit : ‖Billiard.ray s.pose τ‖ ≤ R) :
    Billiard.step (E.wholeSegmentTruncation R) s = Billiard.step E s := by
  let F := E.wholeSegmentTruncation R
  have hfirstF : Billiard.FirstContact F s.pose τ :=
    firstContact_truncated E R s.pose τ hfirst hhit
  have hex : ∃ t : ℝ, Billiard.FirstContact E s.pose t := ⟨τ, hfirst⟩
  have hexF : ∃ t : ℝ, Billiard.FirstContact F s.pose t := ⟨τ, hfirstF⟩
  have htime : Classical.choose hex = τ :=
    Billiard.firstContact_unique (Classical.choose_spec hex) hfirst
  have htimeF : Classical.choose hexF = τ :=
    Billiard.firstContact_unique (Classical.choose_spec hexF) hfirstF
  by_cases hord : ∃ i : E.Index,
      Billiard.OrdinaryContact E (Billiard.ray s.pose τ) s.pose.2 i
  · have hi : Classical.choose hord ∈ E.wholeSegmentIndices R := by
      refine ⟨Billiard.ray s.pose τ,
        ordinaryContact_carrier E _ _ _ (Classical.choose_spec hord), ?_⟩
      simpa only [Metric.mem_closedBall, dist_zero_right] using hhit
    have hordF : ∃ j : F.Index,
        Billiard.OrdinaryContact F (Billiard.ray s.pose τ) s.pose.2 j :=
      ⟨⟨Classical.choose hord, hi⟩,
        ordinaryContact_to_truncation E R _ _ _ hi (Classical.choose_spec hord)⟩
    have hindex : (Classical.choose hordF).1 = Classical.choose hord :=
      Billiard.ordinaryContact_unique
        (ordinaryContact_of_truncation E R _ _ hhit _ (Classical.choose_spec hordF))
        (Classical.choose_spec hord)
    have hmirror : (F.mirror (Classical.choose hordF)).inclination =
        (E.mirror (Classical.choose hord)).inclination := by
      change (E.mirror (Classical.choose hordF).1).inclination = _
      rw [hindex]
    change Billiard.step F s = Billiard.step E s
    simp only [Billiard.step, hs, dif_pos hex, dif_pos hexF, htime, htimeF,
      dif_pos hord, dif_pos hordF]
    rw [hmirror]
  · have hordF : ¬ ∃ j : F.Index,
        Billiard.OrdinaryContact F (Billiard.ray s.pose τ) s.pose.2 j := by
      rintro ⟨j, hj⟩
      exact hord ⟨j.1, ordinaryContact_of_truncation E R _ _ hhit j hj⟩
    change Billiard.step F s = Billiard.step E s
    simp only [Billiard.step, hs, dif_pos hex, dif_pos hexF, htime, htimeF,
      dif_neg hord, dif_neg hordF]

/-- The actual mirror union is closed, by the assumed intersection-local
finiteness and the closedness of every complete segment. -/
theorem mirrors_closed (E : MirrorEnvironment) : IsClosed E.mirrors := by
  have hf : LocallyFinite (fun i : E.Index => (E.mirror i).carrier) := by
    intro x
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
    exact E.locallyFinite (Metric.closedBall x 1) (isCompact_closedBall x 1)
  exact hf.isClosed_iUnion (fun i => (E.mirror i).isClosed_carrier)

/-- If a non-free ray has no least strictly positive contact, contacts occur
arbitrarily close to time zero. A positive contact-free gap would let closedness
produce a positive minimum instead. -/
theorem noFirstContact_hits_arbitrarily_early
    (E : MirrorEnvironment) (p : Phase)
    (hfirst : ¬ ∃ τ : ℝ, Billiard.FirstContact E p τ)
    (hfree : ¬ Billiard.FreeFrom E p) (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ Billiard.ray p t ∈ E.mirrors := by
  by_contra hno
  have hgap : ∀ t : ℝ, 0 < t → t < δ → Billiard.ray p t ∉ E.mirrors :=
    fun t ht hlt hm => hno ⟨t, ht, hlt, hm⟩
  obtain ⟨t, ht, hhit⟩ : ∃ t : ℝ, 0 < t ∧ Billiard.ray p t ∈ E.mirrors := by
    by_contra hnone
    apply hfree
    intro t ht hm
    exact hnone ⟨t, ht, hm⟩
  have hδt : δ ≤ t := by
    by_contra hlt
    exact hgap t ht (lt_of_not_ge hlt) hhit
  let A : Set ℝ := {u | δ ≤ u ∧ Billiard.ray p u ∈ E.mirrors}
  have hray : Continuous (Billiard.ray p) := by
    unfold Billiard.ray
    fun_prop
  have hclosed : IsClosed A :=
    isClosed_Ici.inter ((mirrors_closed E).preimage hray)
  have hnonempty : A.Nonempty := ⟨t, hδt, hhit⟩
  have hbelow : BddBelow A := ⟨δ, fun u hu => hu.1⟩
  have hmin := hclosed.isLeast_csInf hnonempty hbelow
  apply hfirst
  refine ⟨sInf A, lt_of_lt_of_le hδ hmin.1.1, hmin.1.2, ?_⟩
  intro u hu huτ hmu
  have hδu : δ ≤ u := by
    by_contra hlt
    exact hgap u hu (lt_of_not_ge hlt) hmu
  exact (not_lt_of_ge (hmin.2 ⟨hδu, hmu⟩)) huτ

/-- The no-first-contact branch is determined locally near the starting pose,
unless the full ray is free, in which case deleting mirrors keeps it free. -/
theorem step_wholeSegmentTruncation_of_noFirstContact
    (E : MirrorEnvironment) (R : ℝ) (s : Billiard.FlightState)
    (hs : s.status = .live) (hstart : ‖s.pose.1‖ < R)
    (hfirst : ¬ ∃ τ : ℝ, Billiard.FirstContact E s.pose τ) :
    Billiard.step (E.wholeSegmentTruncation R) s = Billiard.step E s := by
  by_cases hfree : Billiard.FreeFrom E s.pose
  · have hfree' : Billiard.FreeFrom (E.wholeSegmentTruncation R) s.pose := by
      intro t ht hm
      exact hfree t ht (E.wholeSegmentTruncation_mirrors_subset R hm)
    have hfirst' : ¬ ∃ τ : ℝ,
        Billiard.FirstContact (E.wholeSegmentTruncation R) s.pose τ := by
      rintro ⟨τ, hτ⟩
      exact hfree' τ hτ.1 hτ.2.1
    exact (Billiard.step_live_free (E.wholeSegmentTruncation R) s hs hfirst' hfree').trans
      (Billiard.step_live_free E s hs hfirst hfree).symm
  · have hearly : ∀ δ : ℝ, 0 < δ → ∃ t : ℝ,
        0 < t ∧ t < δ ∧ Billiard.ray s.pose t ∈ (E.wholeSegmentTruncation R).mirrors := by
      intro δ hδ
      have hη : 0 < min δ (R - ‖s.pose.1‖) := lt_min hδ (sub_pos.mpr hstart)
      obtain ⟨t, ht, htη, hhit⟩ := noFirstContact_hits_arbitrarily_early E s.pose
        hfirst hfree (min δ (R - ‖s.pose.1‖)) hη
      have htδ : t < δ := lt_of_lt_of_le htη (min_le_left _ _)
      have htR : t < R - ‖s.pose.1‖ := lt_of_lt_of_le htη (min_le_right _ _)
      have hray : ‖Billiard.ray s.pose t‖ ≤ ‖s.pose.1‖ + t := by
        unfold Billiard.ray
        calc
          _ ≤ ‖s.pose.1‖ + ‖t • Billiard.velocity s.pose.2‖ := norm_add_le _ _
          _ = _ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, Billiard.norm_velocity, mul_one]
      have hball : Billiard.ray s.pose t ∈ Metric.closedBall (0 : Plane) R := by
        simp only [Metric.mem_closedBall, dist_zero_right]
        linarith
      have hmem : Billiard.ray s.pose t ∈
          (E.wholeSegmentTruncation R).mirrors ∩ Metric.closedBall (0 : Plane) R := by
        rw [E.wholeSegmentTruncation_mirrors_inter_closedBall R]
        exact ⟨hhit, hball⟩
      exact ⟨t, ht, htδ, hmem.1⟩
    have hfirst' : ¬ ∃ τ : ℝ,
        Billiard.FirstContact (E.wholeSegmentTruncation R) s.pose τ := by
      rintro ⟨τ, hτ⟩
      obtain ⟨t, ht, htτ, hm⟩ := hearly τ hτ.1
      exact hτ.2.2 t ht htτ hm
    have hfree' : ¬ Billiard.FreeFrom (E.wholeSegmentTruncation R) s.pose := by
      intro hf
      obtain ⟨t, ht, _, hm⟩ := hearly 1 zero_lt_one
      exact hf t ht hm
    exact (Billiard.step_live_nonminimal (E.wholeSegmentTruncation R) s hs hfirst' hfree').trans
      (Billiard.step_live_nonminimal E s hs hfirst hfree).symm

/-- If the start and the next stored position lie in the truncation ball, the
fixed transition is unchanged. The strict start margin also handles the invalid
no-first-positive-contact branch. This is local trajectory comparison only. -/
theorem step_wholeSegmentTruncation_of_inside
    (E : MirrorEnvironment) (R : ℝ) (s : Billiard.FlightState)
    (hstart : ‖s.pose.1‖ < R) (hnext : ‖(Billiard.step E s).pose.1‖ ≤ R) :
    Billiard.step (E.wholeSegmentTruncation R) s = Billiard.step E s := by
  cases hs : s.status with
  | live =>
      by_cases hfirst : ∃ τ : ℝ, Billiard.FirstContact E s.pose τ
      · have hpose : (Billiard.step E s).pose.1 =
            Billiard.ray s.pose (Classical.choose hfirst) := by
          simp only [Billiard.step, hs, dif_pos hfirst]
          split <;> rfl
        exact step_wholeSegmentTruncation_of_firstContact E R s hs
          (Classical.choose hfirst) (Classical.choose_spec hfirst) (hpose ▸ hnext)
      · exact step_wholeSegmentTruncation_of_noFirstContact E R s hs hstart hfirst
  | free => simp only [Billiard.step, hs]
  | singular => simp only [Billiard.step, hs]
  | invalid => simp only [Billiard.step, hs]

/-- Actual clock-coverage assembly from two local leaves. An assumed failure at
time T confines all stored poses to one fixed whole-segment truncation, so its
entire recursion agrees with the original recursion and also fails at T. -/
theorem regularInitial_of_wholeSegmentTruncations
    (E : MirrorEnvironment) (z : Phase) (hz : z.1 ∈ E.vacant)
    (h : ∀ n : ℕ, Billiard.RegularInitial (E.wholeSegmentTruncation (n : ℝ)) z) :
    Billiard.RegularInitial E z := by
  refine ⟨hz, ?_⟩
  intro T
  by_contra hfail
  have hclock (n : ℕ) : ((Billiard.state E z n).clock : ℝ) < T := by
    by_contra hn
    exact hfail ⟨n, Or.inl (le_of_not_gt hn)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (‖z.1‖ + T)
  have hinside (n : ℕ) : ‖(Billiard.state E z n).pose.1‖ < (N : ℝ) := by
    have hposition := state_position_bound E z n
    linarith [hclock n]
  have heq (n : ℕ) :
      Billiard.state (E.wholeSegmentTruncation (N : ℝ)) z n = Billiard.state E z n := by
    induction n with
    | zero =>
        have hz' : z.1 ∈ (E.wholeSegmentTruncation (N : ℝ)).vacant :=
          fun hmem => hz (E.wholeSegmentTruncation_mirrors_subset (N : ℝ) hmem)
        simp [Billiard.state, Billiard.initialState, hz, hz']
    | succ n ih =>
        change Billiard.step (E.wholeSegmentTruncation (N : ℝ))
          (Billiard.state (E.wholeSegmentTruncation (N : ℝ)) z n) =
            Billiard.step E (Billiard.state E z n)
        rw [ih]
        exact step_wholeSegmentTruncation_of_inside E (N : ℝ) (Billiard.state E z n)
          (hinside n) (hinside (n + 1)).le
  obtain ⟨n, hn⟩ := (h N).2 T
  rw [heq n] at hn
  exact hfail ⟨n, hn⟩

end TraceLocality

/-- Local existence for every whole-segment truncation gives one global physical
trace. This statement requires no escape input and supplies no escape conclusion.
The operational/physical bridge is an explicitly shared upstream obligation;
that bridge must not in turn depend on this theorem or on local escape. -/
theorem globalTrace_of_wholeSegmentTruncations
    (E : MirrorEnvironment) (z : Phase) (hz : z.1 ∈ E.vacant)
    (h : ∀ n : ℕ, ∃ X : ℝ≥0 → Plane,
      Billiard.GlobalTrace (E.wholeSegmentTruncation (n : ℝ)) z X) :
    ∃ X : ℝ≥0 → Plane, Billiard.GlobalTrace E z X := by
  apply (Billiard.regular_iff_globalTrace E z).mp
  apply TraceLocality.regularInitial_of_wholeSegmentTruncations E z hz
  intro n
  exact (Billiard.regular_iff_globalTrace (E.wholeSegmentTruncation (n : ℝ)) z).mpr (h n)

/-- Retain the actual ordinary first-contact mirror of a flight whose endpoint
lies in the truncation ball. Nothing is clipped and the flight is unchanged. -/
theorem flightStep_wholeSegmentTruncation
    (E : MirrorEnvironment) (p q : Phase) (τ : ℝ) (i : E.Index)
    (hstep : Billiard.FlightStep E p q τ i) (R : ℝ)
    (hhit : ‖Billiard.ray p τ‖ ≤ R) :
    ∃ j : (E.wholeSegmentTruncation R).Index,
      Billiard.FlightStep (E.wholeSegmentTruncation R) p q τ j := by
  obtain ⟨hfirst, hord, hq⟩ := hstep
  have hcarrier : Billiard.ray p τ ∈ (E.mirror i).carrier := by
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (E.mirror i).inclination
    have hinterior := hord.1
    rw [(E.mirror i).relativeInterior_of_angle θ hθ] at hinterior
    rw [(E.mirror i).carrier_of_angle θ hθ]
    exact (openSegment_subset_segment ℝ _ _) hinterior
  have hi : i ∈ E.wholeSegmentIndices R := by
    refine ⟨Billiard.ray p τ, hcarrier, ?_⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hhit
  refine ⟨⟨i, hi⟩, ?_, ?_, hq⟩
  · refine ⟨hfirst.1, ?_, ?_⟩
    · change Billiard.ray p τ ∈ ⋃ j : (E.wholeSegmentTruncation R).Index,
        ((E.wholeSegmentTruncation R).mirror j).carrier
      exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hcarrier⟩
    · intro t ht htτ hmem
      exact hfirst.2.2 t ht htτ (E.wholeSegmentTruncation_mirrors_subset R hmem)
  · refine ⟨hord.1, ?_, hord.2.2⟩
    intro j hj
    exact hord.2.1 j.1 (fun heq => hj (Subtype.ext heq))

/-- A free terminal ray remains free after deleting mirrors. -/
theorem freeFrom_wholeSegmentTruncation
    (E : MirrorEnvironment) (p : Phase) (hfree : Billiard.FreeFrom E p) (R : ℝ) :
    Billiard.FreeFrom (E.wholeSegmentTruncation R) p := by
  intro t ht hmem
  exact hfree t ht (E.wholeSegmentTruncation_mirrors_subset R hmem)

/-- A bounded genuine trajectory is a trajectory of the finite whole-segment
truncation, with exactly the same position function, phases, and clocks.
General position and a uniform mirror-length bound are not needed here. -/
theorem globalTrace_wholeSegmentTruncation
    (E : MirrorEnvironment) (z : Phase) (X : ℝ≥0 → Plane)
    (hX : Billiard.GlobalTrace E z X) (R : ℝ)
    (hbound : ∀ t : ℝ≥0, ‖X t‖ ≤ R) :
    Billiard.GlobalTrace (E.wholeSegmentTruncation R) z X := by
  obtain ⟨hz, q, T, hq, hT, htrace⟩ := hX
  refine ⟨?_, q, T, hq, hT, ?_⟩
  · exact fun hmem => hz (E.wholeSegmentTruncation_mirrors_subset R hmem)
  · rcases htrace with hfinite | hinfinite
    · obtain ⟨N, hstep, hfree, hleg, htail⟩ := hfinite
      left
      refine ⟨N, ?_, freeFrom_wholeSegmentTruncation E (q N) hfree R, hleg, htail⟩
      intro n hn
      obtain ⟨i, hi⟩ := hstep n hn
      apply flightStep_wholeSegmentTruncation E (q n) (q (n + 1))
        ((T (n + 1) : ℝ) - (T n : ℝ)) i hi R
      have hclock : T n ≤ T (n + 1) := by
        exact_mod_cast (sub_pos.mp hi.1.1).le
      rw [← hleg n hn (T (n + 1)) hclock le_rfl]
      exact hbound (T (n + 1))
    · obtain ⟨hstep, hcover, hleg⟩ := hinfinite
      right
      refine ⟨?_, hcover, hleg⟩
      intro n
      obtain ⟨i, hi⟩ := hstep n
      apply flightStep_wholeSegmentTruncation E (q n) (q (n + 1))
        ((T (n + 1) : ℝ) - (T n : ℝ)) i hi R
      have hclock : T n ≤ T (n + 1) := by
        exact_mod_cast (sub_pos.mp hi.1.1).le
      rw [← hleg n (T (n + 1)) hclock le_rfl]
      exact hbound (T (n + 1))

#print axioms TraceLocality.step_position_bound
#print axioms TraceLocality.state_position_bound
#print axioms TraceLocality.firstContact_truncated
#print axioms TraceLocality.ordinaryContact_carrier
#print axioms TraceLocality.ordinaryContact_of_truncation
#print axioms TraceLocality.ordinaryContact_to_truncation
#print axioms TraceLocality.step_wholeSegmentTruncation_of_firstContact
#print axioms TraceLocality.mirrors_closed
#print axioms TraceLocality.noFirstContact_hits_arbitrarily_early
#print axioms TraceLocality.step_wholeSegmentTruncation_of_noFirstContact
#print axioms TraceLocality.step_wholeSegmentTruncation_of_inside
#print axioms TraceLocality.regularInitial_of_wholeSegmentTruncations
#print axioms globalTrace_of_wholeSegmentTruncations
#print axioms flightStep_wholeSegmentTruncation
#print axioms freeFrom_wholeSegmentTruncation
#print axioms globalTrace_wholeSegmentTruncation

end Q32.Geometry
