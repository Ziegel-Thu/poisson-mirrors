import GeometryEndpointDistance
import GeometryMirrorSideFiber

/-! Radial and dense-approximation foundations for the endpoint completion fiber. -/

noncomputable section
open Set Filter
open scoped Topology

namespace Q32Legacy

/-- A radial approach to the endpoint on the negative real axis, away from the slit. -/
def endpointRadialPoint (g : OrientedRigidMotion) (R : ℝ) (n : ℕ) : Plane :=
  g.apply (((-(R / ((n : ℝ) + 2)) : ℝ) : ℂ))

private theorem endpoint_radial_mem (g : OrientedRigidMotion) (R : ℝ) (hR : 0 < R)
    (n : ℕ) : endpointRadialPoint g R n ∈ g.apply '' slitDisk R := by
  have hd : 0 < (n : ℝ) + 2 := by positivity
  have hp : 0 < R / ((n : ℝ) + 2) := div_pos hR hd
  have hlt : R / ((n : ℝ) + 2) < R := by
    apply (div_lt_iff₀ hd).2
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  refine ⟨_, ?_, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_of_pos hp]
    exact hlt
  · simp only [Set.mem_setOf_eq, Complex.ofReal_im, Complex.ofReal_re]
    intro h
    linarith [h.2]

private theorem endpoint_radial_tendsto (g : OrientedRigidMotion) (R : ℝ) :
    Tendsto (endpointRadialPoint g R) atTop (𝓝 (g.apply 0)) := by
  have hd : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => R / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have hn : Tendsto (fun n : ℕ => -(R / ((n : ℝ) + 2))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using hq.neg
  have hc : Tendsto (fun n : ℕ => (((-(R / ((n : ℝ) + 2)) : ℝ) : ℂ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hn
  change Tendsto (fun n => endpointRadialPoint g R n) atTop (𝓝 (g.apply 0))
  simpa only [endpointRadialPoint, Function.comp_def] using
    (g.isometry.continuous.tendsto 0).comp hc

/-- Every completion point over the ball's center has a full tail of canonical
approximants in the actual local set, retaining both limits. This does not assume
that the local set is contained in the chosen component. -/
private theorem completion_fiber_local_approximation (U V S : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (p : ℂ) (R : ℝ) (hR : 0 < R) (hUV : U ⊆ V)
    (hmodel : V ∩ Metric.ball p R = S) (η : IntrinsicCompletion U)
    (hη : intrinsicCompletionPosition U η = p) :
    ∃ y : ℕ → IntrinsicDomain U,
      (∀ n, intrinsicDomainPosition U (y n) ∈ S) ∧
      Tendsto (fun n => intrinsicDomainPosition U (y n)) atTop (𝓝 p) ∧
      Tendsto (fun n => intrinsicCompletionInclusion U (y n)) atTop (𝓝 η) := by
  have hdense : η ∈ closure (Set.range (intrinsicCompletionInclusion U)) :=
    intrinsicCompletionInclusion_denseRange U η
  obtain ⟨z, hz, hzlim⟩ := mem_closure_iff_seq_limit.mp hdense
  choose x hx using hz
  have hξ : Tendsto (fun n => intrinsicCompletionInclusion U (x n)) atTop (𝓝 η) := by
    simpa only [hx] using hzlim
  have hpseq : Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (𝓝 p) := by
    have h := ((intrinsicCompletionPosition_continuous U).tendsto η).comp hξ
    rw [hη] at h
    simpa only [Function.comp_def, intrinsicCompletionPosition_inclusion] using h
  have hnear : ∀ᶠ n in atTop, intrinsicDomainPosition U (x n) ∈ Metric.ball p R :=
    hpseq.eventually (Metric.ball_mem_nhds p hR)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hnear
  let y : ℕ → IntrinsicDomain U := fun n => x (n + N)
  refine ⟨y, ?_, hpseq.comp (tendsto_add_atTop_nat N),
    hξ.comp (tendsto_add_atTop_nat N)⟩
  intro n
  rw [← hmodel]
  exact ⟨hUV (y n).point.property, hN (n + N) (Nat.le_add_left N n)⟩

/-- The negative radial sequence defines an actual completion point shared by
all processes in the same contained slit which approach its endpoint. -/
theorem exists_slit_completion (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (g : OrientedRigidMotion) (R : ℝ) (hR : 0 < R)
    (hSU : g.apply '' slitDisk R ⊆ U) :
    ∃ x : ℕ → IntrinsicDomain U, ∃ ξ : IntrinsicCompletion U,
      (∀ n, intrinsicDomainPosition U (x n) = endpointRadialPoint g R n) ∧
      (∀ n, intrinsicDomainPosition U (x n) ∈ g.apply '' slitDisk R) ∧
      CauchySeq x ∧
      Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (nhds (g.apply 0)) ∧
      Tendsto (fun n => intrinsicCompletionInclusion U (x n)) atTop (nhds ξ) ∧
      intrinsicCompletionPosition U ξ = g.apply 0 ∧
      IsSideCompletionLimit U (g.apply '' slitDisk R) (g.apply 0) ξ := by
  have hm (n : ℕ) : endpointRadialPoint g R n ∈ g.apply '' slitDisk R :=
    endpoint_radial_mem g R hR n
  let x : ℕ → IntrinsicDomain U := fun n => ⟨⟨endpointRadialPoint g R n, hSU (hm n)⟩⟩
  have hx (n : ℕ) : intrinsicDomainPosition U (x n) ∈ g.apply '' slitDisk R := hm n
  have hp : Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (𝓝 (g.apply 0)) :=
    endpoint_radial_tendsto g R
  have hc : CauchySeq x := endpoint_slit_sequence_cauchy U g R hR hSU x hx hp
  have hcc : CauchySeq (fun n => intrinsicCompletionInclusion U (x n)) :=
    (intrinsicCompletionInclusion_isometry U).uniformContinuous.comp_cauchySeq hc
  obtain ⟨ξ, hξ⟩ := cauchySeq_tendsto_of_complete hcc
  have hpos : intrinsicCompletionPosition U ξ = g.apply 0 := by
    apply tendsto_nhds_unique _ hp
    simpa only [Function.comp_def, intrinsicCompletionPosition_inclusion] using
      ((intrinsicCompletionPosition_continuous U).tendsto ξ).comp hξ
  refine ⟨x, ξ, ?_, hx, hc, hp, hξ, hpos, ?_⟩
  · intro n
    rfl
  · refine ⟨x, hx, hp, hξ, ?_⟩
    intro y hy hyp
    apply hξ.congr_dist
    have hd := endpoint_slit_sequences_dist_tendsto_zero U g R hR hSU x y hx hy hp hyp
    convert hd using 1
    funext n
    exact (intrinsicCompletionInclusion_isometry U).dist_eq (x n) (y n)

namespace MirrorEnvironment

/-- The actual endpoint fiber is empty if its local slit does not meet the
chosen component, and is a singleton whenever that intersection is nonempty. -/
theorem exists_endpoint_fiber (E : Q32Legacy.MirrorEnvironment) [Finite E.Index]
    (hE : Q32Legacy.GeneralPosition E) (i : E.Index) (p : Q32Legacy.Plane)
    (hp : p ∈ (E.mirror i).endpoints) (q : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))] :
    ∃ R : ℝ, 0 < R ∧ ∃ g : Q32Legacy.OrientedRigidMotion,
      g.apply 0 = p ∧
      E.vacant ∩ Metric.ball p R = g.apply '' Q32Legacy.slitDisk R ∧
      (∀ ξ : Q32Legacy.IntrinsicCompletion (Q32Legacy.vacantComponent E q),
        Q32Legacy.intrinsicCompletionPosition (Q32Legacy.vacantComponent E q) ξ = p →
          ((E.vacant ∩ Metric.ball p R) ∩ Q32Legacy.vacantComponent E q).Nonempty) ∧
      (((E.vacant ∩ Metric.ball p R) ∩ Q32Legacy.vacantComponent E q).Nonempty →
        ∃ ξ : Q32Legacy.IntrinsicCompletion (Q32Legacy.vacantComponent E q),
          Q32Legacy.intrinsicCompletionPosition (Q32Legacy.vacantComponent E q) ξ = p ∧
          Q32Legacy.IsSideCompletionLimit (Q32Legacy.vacantComponent E q)
            (g.apply '' Q32Legacy.slitDisk R) p ξ ∧
          ∀ η : Q32Legacy.IntrinsicCompletion (Q32Legacy.vacantComponent E q),
            Q32Legacy.intrinsicCompletionPosition (Q32Legacy.vacantComponent E q) η = p → η = ξ) := by
  obtain ⟨R, hR, g, hg, _, _, hlocal, _, hcomponent⟩ :=
    E.exists_endpoint_slit_model hE i p hp
  let U := vacantComponent E q
  refine ⟨R, hR, g, hg, hlocal, ?_, ?_⟩
  · intro η hη
    obtain ⟨y, hy, _, _⟩ := completion_fiber_local_approximation U E.vacant
      (g.apply '' slitDisk R) p R hR (vacantComponent_subset E q) hlocal η hη
    refine ⟨intrinsicDomainPosition U (y 0), ?_, (y 0).point.property⟩
    rw [hlocal]
    exact hy 0
  · intro hmeet
    have hSU : g.apply '' slitDisk R ⊆ U := by
      rw [← hlocal]
      exact (hcomponent q hmeet).1
    obtain ⟨x, ξ, _, _, _, _, _, hpos, hlimit⟩ :=
      exists_slit_completion U g R hR hSU
    refine ⟨ξ, ?_, ?_, ?_⟩
    · simpa only [hg] using hpos
    · simpa only [hg] using hlimit
    · intro η hη
      obtain ⟨y, hy, hyp, hyη⟩ := completion_fiber_local_approximation U E.vacant
        (g.apply '' slitDisk R) p R hR (vacantComponent_subset E q) hlocal η hη
      have hyp' : Tendsto (fun n => intrinsicDomainPosition U (y n)) atTop (𝓝 (g.apply 0)) := by
        simpa only [hg] using hyp
      obtain ⟨_, _, _, _, hunique⟩ := hlimit
      exact tendsto_nhds_unique hyη (hunique y hy hyp')

end MirrorEnvironment

#print axioms Q32Legacy.endpointRadialPoint
#print axioms Q32Legacy.endpoint_radial_mem
#print axioms Q32Legacy.endpoint_radial_tendsto
#print axioms Q32Legacy.completion_fiber_local_approximation
#print axioms Q32Legacy.exists_slit_completion
#print axioms Q32Legacy.MirrorEnvironment.exists_endpoint_fiber

end Q32Legacy
