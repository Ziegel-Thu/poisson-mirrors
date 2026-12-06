import BilliardRawStepMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.MetricSpace.Cauchy

/-! The actual all-real-time totalized position is jointly measurable. At points
with no convergent prefix sequence the model's original fallback is used. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Q32.BilliardRaw
open PoissonModel Billiard

theorem measurable_prefixPosition_joint (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    Measurable (fun q : Raw × (Phase × ℝ) =>
      prefixPosition (RandomBilliard.environment ε hε q.1) q.2.1 n q.2.2) := by
  classical
  induction n with
  | zero => exact measurable_snd.fst.fst
  | succ n ih =>
    let A := Raw × (Phase × ℝ)
    let z (q : A) := (q.1, q.2.1)
    let t (q : A) := q.2.2
    have hz : Measurable z := measurable_fst.prodMk measurable_snd.fst
    have ht : Measurable t := measurable_snd.snd
    let clock (n : ℕ) (q : A) : ℝ :=
      (state (RandomBilliard.environment ε hε q.1) q.2.1 n).clock
    let pose (n : ℕ) (q : A) : Phase :=
      (state (RandomBilliard.environment ε hε q.1) q.2.1 n).pose
    let status (n : ℕ) (q : A) :=
      (state (RandomBilliard.environment ε hε q.1) q.2.1 n).status
    have hclock (k : ℕ) : Measurable (clock k) :=
      measurable_coe_nnreal_real.comp ((measurable_state_clock ε hε k).comp hz)
    have hpose (k : ℕ) : Measurable (pose k) := (measurable_state_pose ε hε k).comp hz
    have hfree (k : ℕ) : MeasurableSet {q | status k q = .free} :=
      ((measurable_state_status ε hε k).comp hz) (measurableSet_singleton _)
    have hr : Measurable (fun q => ray (pose n q) (t q - clock n q)) :=
      BilliardRawContact.measurable_ray.comp ((hpose n).prodMk (ht.sub (hclock n)))
    change Measurable (fun q : A =>
      if t q ≤ clock n q then prefixPosition
        (RandomBilliard.environment ε hε q.1) q.2.1 n q.2.2
      else if status n q = .free ∨ status (n + 1) q = .free then
        ray (pose n q) (t q - clock n q)
      else if t q ≤ clock (n + 1) q then ray (pose n q) (t q - clock n q)
      else (pose (n + 1) q).1)
    exact ih.ite (measurableSet_le ht (hclock n))
      (hr.ite ((hfree n).union (hfree (n + 1)))
        (hr.ite (measurableSet_le ht (hclock (n + 1))) (hpose (n + 1)).fst))

private theorem measurableSet_prefix_cauchy {A : Type*} [MeasurableSpace A]
    (u : ℕ → A → Plane) (hu : ∀ n, Measurable (u n)) :
    MeasurableSet {x | CauchySeq (fun n => u n x)} := by
  classical
  have heq : {x | CauchySeq (fun n => u n x)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ n : ℕ,
        {x | dist (u (N + m) x) (u (N + n) x) < 1 / ((k : ℝ) + 1)} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion, Metric.cauchySeq_iff]
    constructor
    · intro h k
      obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨N, fun m n => hN (N + m) (by omega) (N + n) (by omega)⟩
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, ?_⟩
      intro m hm n hn
      have h1 : N + (m - N) = m := by omega
      have h2 : N + (n - N) = n := by omega
      have hb := hN (m - N) (n - N)
      rw [h1, h2] at hb
      exact hb.trans hk
  rw [heq]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun n =>
      measurableSet_lt ((hu (N + m)).dist (hu (N + n))) measurable_const

theorem position_joint_measurable (ε : ℝ) (hε : 0 < ε) :
    RandomBilliard.positionMeasurableStatement ε hε := by
  classical
  let A := Raw × (Phase × ℝ)
  let u (n : ℕ) (q : A) :=
    prefixPosition (RandomBilliard.environment ε hε q.1) q.2.1 n q.2.2
  let S := {q : A | CauchySeq (fun n => u n q)}
  let T := {q : A | 0 ≤ q.2.2} ∩ S
  have hT : MeasurableSet T :=
    (measurableSet_le measurable_const measurable_snd.snd).inter
      (measurableSet_prefix_cauchy u (measurable_prefixPosition_joint ε hε))
  let g (n : ℕ) (q : A) := if q ∈ T then u n q else q.2.1.1
  have hg (n : ℕ) : Measurable (g n) :=
    (measurable_prefixPosition_joint ε hε n).ite hT measurable_snd.fst.fst
  unfold RandomBilliard.positionMeasurableStatement
  apply measurable_of_tendsto_metrizable hg
  apply tendsto_pi_nhds.mpr
  intro q
  by_cases htime : q.2.2 < 0
  · have hq : q ∉ T := fun hh => (not_le_of_gt htime) hh.1
    simpa only [g, hq, if_false, position, htime, if_true] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => q.2.1.1) atTop (𝓝 q.2.1.1))
  · by_cases hc : CauchySeq (fun n => u n q)
    · have hq : q ∈ T := ⟨le_of_not_gt htime, hc⟩
      have hex := cauchySeq_tendsto_of_complete hc
      change ∃ x, Tendsto (fun n => prefixPosition
        (RandomBilliard.environment ε hε q.1) q.2.1 n q.2.2) atTop (𝓝 x) at hex
      simpa only [g, hq, if_true, position, htime, if_false, dif_pos hex, u] using hex.choose_spec
    · have hq : q ∉ T := fun hh => hc hh.2
      have hn : ¬ ∃ x, Tendsto (fun n => prefixPosition
        (RandomBilliard.environment ε hε q.1) q.2.1 n q.2.2) atTop (𝓝 x) :=
        fun ⟨_, h⟩ => hc h.cauchySeq
      simpa only [g, hq, if_false, position, htime, dif_neg hn] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => q.2.1.1) atTop (𝓝 q.2.1.1))

#print axioms position_joint_measurable
end Q32.BilliardRaw
