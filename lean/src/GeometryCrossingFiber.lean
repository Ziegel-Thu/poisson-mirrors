import GeometryMirrorCrossing
import GeometryMirrorSideFiber

/-! Completion fibers at actual transverse mirror crossings. -/

noncomputable section
open Set Filter
open scoped Topology ENNReal

namespace Q32Legacy

private def crossingLinear (g : OrientedRigidMotion) : Plane →ₗ[ℝ] ℝ :=
  Complex.imLm.comp (LinearMap.mulLeft ℝ (g.symm.rotation : ℂ))

private theorem crossing_centered_coordinate (g : OrientedRigidMotion) (p : Plane)
    (hg : g.apply 0 = p) (v : Plane) :
    (g.symm.apply (p + v)).im = crossingLinear g v := by
  have h0 : (g.symm.apply p).im = 0 := by rw [← hg]; simp
  simp only [OrientedRigidMotion.apply, mul_add, Complex.add_im] at h0 ⊢
  change (g.symm.rotation * p).im + (g.symm.rotation * v).im +
    g.symm.translation.im = (g.symm.rotation * v).im
  linarith

private def crossingRadialPoint (p z : Plane) (n : ℕ) : Plane :=
  p + (1 / ((n : ℝ) + 2)) • (z - p)

private theorem crossing_radial_mem (g h : OrientedRigidMotion) (p z : Plane) (r : ℝ)
    (hg : g.apply 0 = p) (hh : h.apply 0 = p) (a b : Bool)
    (hz : z ∈ crossingSector g h p r a b) (n : ℕ) :
    crossingRadialPoint p z n ∈ crossingSector g h p r a b := by
  let t : ℝ := 1 / ((n : ℝ) + 2)
  have hd : 0 < (n : ℝ) + 2 := by positivity
  have ht : 0 < t := div_pos zero_lt_one hd
  have ht1 : t ≤ 1 := by
    dsimp [t]
    apply (div_le_one hd).2
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hzball : dist z p < r := hz.1.1
  have hball : crossingRadialPoint p z n ∈ Metric.ball p r := by
    rw [Metric.mem_ball]
    change dist (p + t • (z - p)) p < r
    rw [dist_eq_norm]
    have hnorm : ‖p + t • (z - p) - p‖ = t * dist z p := by
      rw [show p + t • (z - p) - p = t • (z - p) by abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht, dist_eq_norm]
    rw [hnorm]
    have hn := dist_nonneg (x := z) (y := p)
    nlinarith
  have hcoord (k : OrientedRigidMotion) (hk : k.apply 0 = p) :
      (k.symm.apply (crossingRadialPoint p z n)).im = t * (k.symm.apply z).im := by
    change (k.symm.apply (p + t • (z - p))).im = _
    rw [crossing_centered_coordinate k p hk, map_smul]
    have heq : (k.symm.apply z).im = crossingLinear k (z - p) := by
      simpa only [add_sub_cancel] using crossing_centered_coordinate k p hk (z - p)
    rw [heq]
    rfl
  refine ⟨⟨hball, ?_⟩, ?_⟩
  · have hc := hcoord g hg
    have hs := hz.1.2
    cases a <;> simp only [orientedLineSide, Set.mem_setOf_eq, Bool.false_eq_true,
      ↓reduceIte] at hs ⊢ <;> rw [hc] <;> nlinarith
  · have hc := hcoord h hh
    have hs := hz.2
    cases b <;> simp only [orientedLineSide, Set.mem_setOf_eq, Bool.false_eq_true,
      ↓reduceIte] at hs ⊢ <;> rw [hc] <;> nlinarith

private theorem crossing_radial_tendsto (p z : Plane) :
    Tendsto (crossingRadialPoint p z) atTop (𝓝 p) := by
  change Tendsto (fun n => crossingRadialPoint p z n) atTop (𝓝 p)
  have hd : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  simpa only [crossingRadialPoint, zero_smul, add_zero] using
    tendsto_const_nhds.add (hq.smul tendsto_const_nhds :
      Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2)) • (z - p)) atTop (𝓝 ((0 : ℝ) • (z - p))))

private theorem crossing_sector_dist (U S : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (hconv : Convex ℝ S) (hSU : S ⊆ U) (x y : IntrinsicDomain U)
    (hx : intrinsicDomainPosition U x ∈ S) (hy : intrinsicDomainPosition U y ∈ S) :
    dist x y = dist (intrinsicDomainPosition U x) (intrinsicDomainPosition U y) := by
  rw [dist_edist, intrinsicDomain_edist_eq,
    intrinsicEDist_eq_edist_of_segment_subset U x.point y.point
      ((hconv.segment_subset hx hy).trans hSU), ← dist_edist]
  rfl

private theorem crossing_sector_cauchy (U S : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (hconv : Convex ℝ S) (hSU : S ⊆ U) (x : ℕ → IntrinsicDomain U) (p : ℂ)
    (hx : ∀ n, intrinsicDomainPosition U (x n) ∈ S)
    (hp : Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (𝓝 p)) :
    CauchySeq x := by
  have hc : CauchySeq (fun n => intrinsicDomainPosition U (x n)) := hp.cauchySeq
  rw [Metric.cauchySeq_iff] at hc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc ε hε
  refine ⟨N, ?_⟩
  intro m hm n hn
  rw [crossing_sector_dist U S hconv hSU _ _ (hx m) (hx n)]
  exact hN m hm n hn

private theorem crossing_sector_same_limit (U S : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (hconv : Convex ℝ S) (hSU : S ⊆ U)
    (x y : ℕ → IntrinsicDomain U) (p : ℂ) (ξ : IntrinsicCompletion U)
    (hx : ∀ n, intrinsicDomainPosition U (x n) ∈ S)
    (hy : ∀ n, intrinsicDomainPosition U (y n) ∈ S)
    (hxp : Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (𝓝 p))
    (hyp : Tendsto (fun n => intrinsicDomainPosition U (y n)) atTop (𝓝 p))
    (hξ : Tendsto (fun n => intrinsicCompletionInclusion U (x n)) atTop (𝓝 ξ)) :
    Tendsto (fun n => intrinsicCompletionInclusion U (y n)) atTop (𝓝 ξ) := by
  apply hξ.congr_dist
  have hd := hxp.dist hyp
  simp only [dist_self] at hd
  convert hd using 1
  funext n
  rw [(intrinsicCompletionInclusion_isometry U).dist_eq,
    crossing_sector_dist U S hconv hSU _ _ (hx n) (hy n)]

/-- The selected actual sector has a radial completion limit, witnessed by its
    genuine Euclidean radial sequence. -/
private theorem crossing_sector_completion (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (g h : OrientedRigidMotion) (p : Plane) (r : ℝ) (a b : Bool)
    (hg : g.apply 0 = p) (hh : h.apply 0 = p)
    (hconv : Convex ℝ (crossingSector g h p r a b))
    (hne : (crossingSector g h p r a b).Nonempty)
    (hSU : crossingSector g h p r a b ⊆ U) :
    ∃ ξ : IntrinsicCompletion U,
      IsSideCompletionLimit U (crossingSector g h p r a b) p ξ := by
  obtain ⟨z, hz⟩ := hne
  have hm (n : ℕ) : crossingRadialPoint p z n ∈ crossingSector g h p r a b :=
    crossing_radial_mem g h p z r hg hh a b hz n
  let x : ℕ → IntrinsicDomain U := fun n => ⟨⟨crossingRadialPoint p z n, hSU (hm n)⟩⟩
  have hx (n : ℕ) : intrinsicDomainPosition U (x n) ∈ crossingSector g h p r a b := hm n
  have hp : Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (𝓝 p) :=
    crossing_radial_tendsto p z
  have hc := crossing_sector_cauchy U _ hconv hSU x p hx hp
  have hcc : CauchySeq (fun n => intrinsicCompletionInclusion U (x n)) :=
    (intrinsicCompletionInclusion_isometry U).uniformContinuous.comp_cauchySeq hc
  obtain ⟨ξ, hξ⟩ := cauchySeq_tendsto_of_complete hcc
  refine ⟨ξ, x, hx, hp, hξ, ?_⟩
  intro y hy hyp
  exact crossing_sector_same_limit U _ hconv hSU x y p ξ hx hy hp hyp hξ

private theorem crossing_sector_in_component
    (E : MirrorEnvironment) (p : Plane) (r : ℝ) (S : Set Plane)
    (hconn : IsConnected S) (hsub : S ⊆ E.vacant ∩ Metric.ball p r)
    (hlocal : ∀ x ∈ S, connectedComponentIn (E.vacant ∩ Metric.ball p r) x = S)
    (q : Plane) (hmeet : (S ∩ vacantComponent E q).Nonempty) :
    S ⊆ vacantComponent E q ∧
      ∀ x ∈ S, connectedComponentIn (vacantComponent E q ∩ Metric.ball p r) x = S := by
  obtain ⟨y, hyS, hyC⟩ := hmeet
  have hSC : S ⊆ vacantComponent E q := by
    have hSy : S ⊆ connectedComponentIn E.vacant y :=
      hconn.isPreconnected.subset_connectedComponentIn hyS (hsub.trans inter_subset_left)
    have heq : connectedComponentIn E.vacant q = connectedComponentIn E.vacant y :=
      connectedComponentIn_eq hyC
    change S ⊆ connectedComponentIn E.vacant q
    rw [heq]
    exact hSy
  refine ⟨hSC, ?_⟩
  intro x hx
  apply Subset.antisymm
  · calc
      connectedComponentIn (vacantComponent E q ∩ Metric.ball p r) x ⊆
          connectedComponentIn (E.vacant ∩ Metric.ball p r) x :=
        connectedComponentIn_mono x (inter_subset_inter_left _ (vacantComponent_subset E q))
      _ = S := hlocal x hx
  · exact hconn.isPreconnected.subset_connectedComponentIn hx
      (fun _ hz => ⟨hSC hz, (hsub hz).2⟩)

/-- A Cauchy approximation approaching the crossing is eventually in one
    actual local component, not merely in one subsequence. -/
private theorem crossing_eventually_one_component (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (g h : OrientedRigidMotion) (p : Plane) (r : ℝ) (hr : 0 < r)
    (hcover : U ∩ Metric.ball p r ⊆ ⋃ a : Bool, ⋃ b : Bool, crossingSector g h p r a b)
    (hcc : ∀ a b : Bool, ∀ z ∈ crossingSector g h p r a b, z ∈ U →
      connectedComponentIn (U ∩ Metric.ball p r) z = crossingSector g h p r a b)
    (x : ℕ → IntrinsicDomain U) (ξ : IntrinsicCompletion U)
    (hp : Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (𝓝 p))
    (hξ : Tendsto (fun n => intrinsicCompletionInclusion U (x n)) atTop (𝓝 ξ)) :
    ∃ a b : Bool, ∀ᶠ n in atTop, intrinsicDomainPosition U (x n) ∈ crossingSector g h p r a b := by
  have hc := Metric.cauchySeq_iff.mp hξ.cauchySeq
  obtain ⟨N₁, hN₁⟩ := hc r hr
  have hnear : ∀ᶠ n in atTop, dist (intrinsicDomainPosition U (x n)) p < r / 4 :=
    hp.eventually (Metric.ball_mem_nhds p (by positivity : 0 < r / 4))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hnear
  let N := max N₁ N₂
  have hphys (n : ℕ) (hn : N ≤ n) :
      dist (intrinsicDomainPosition U (x n)) p < r / 4 :=
    hN₂ n (le_trans (le_max_right _ _) hn)
  have hball (n : ℕ) (hn : N ≤ n) : intrinsicDomainPosition U (x n) ∈ Metric.ball p r := by
    rw [Metric.mem_ball]
    have := hphys n hn
    linarith
  have hbarrier (m n : ℕ) (hm : N ≤ m) (hn : N ≤ n)
      (hne : connectedComponentIn (U ∩ Metric.ball p r) ((x m).point : ℂ) ≠
        connectedComponentIn (U ∩ Metric.ball p r) ((x n).point : ℂ)) : False := by
    have hfinite : intrinsicEDist U (x m).point (x n).point ≠ ⊤ :=
      (intrinsicEDist_lt_top (Fact.out : IsOpen U) (Fact.out : IsConnected U)
        (x m).point (x n).point).ne
    have hbound := intrinsicEDist_lower_of_local_components_ne U (x m).point (x n).point p r
      (hball m hm) (hball n hn) hne
    have hreal := (ENNReal.ofReal_le_iff_le_toReal hfinite).mp hbound
    rw [← intrinsicDomain_dist_eq U (x m) (x n)] at hreal
    have hdist := hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    rw [(intrinsicCompletionInclusion_isometry U).dist_eq] at hdist
    have hm' := hphys m hm
    have hn' := hphys n hn
    change dist ((x m).point : ℂ) p < r / 4 at hm'
    change dist ((x n).point : ℂ) p < r / 4 at hn'
    linarith
  have hbase := hcover ⟨(x N).point.property, hball N le_rfl⟩
  obtain ⟨a, b, hab⟩ : ∃ a b : Bool, intrinsicDomainPosition U (x N) ∈ crossingSector g h p r a b := by
    simpa only [mem_iUnion, intrinsicDomainPosition] using hbase
  refine ⟨a, b, Filter.eventually_atTop.mpr ⟨N, ?_⟩⟩
  intro n hn
  have heq : connectedComponentIn (U ∩ Metric.ball p r) ((x N).point : ℂ) =
      connectedComponentIn (U ∩ Metric.ball p r) ((x n).point : ℂ) := by
    by_contra hne
    exact hbarrier N n le_rfl hn hne
  have hmem : ((x n).point : ℂ) ∈ connectedComponentIn (U ∩ Metric.ball p r) ((x n).point : ℂ) :=
    mem_connectedComponentIn ⟨(x n).point.property, hball n hn⟩
  rw [← heq] at hmem
  change intrinsicDomainPosition U (x n) ∈
    connectedComponentIn (U ∩ Metric.ball p r) (intrinsicDomainPosition U (x N)) at hmem
  rw [hcc a b _ hab (x N).point.property] at hmem
  exact hmem

private theorem crossing_position_of_limit (U S : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (p : ℂ)
    (ξ : IntrinsicCompletion U) (h : IsSideCompletionLimit U S p ξ) :
    intrinsicCompletionPosition U ξ = p := by
  obtain ⟨x, _, hp, hξ, _⟩ := h
  apply tendsto_nhds_unique _ hp
  simpa only [Function.comp_def, intrinsicCompletionPosition_inclusion] using
    ((intrinsicCompletionPosition_continuous U).tendsto ξ).comp hξ

namespace MirrorEnvironment

theorem exists_crossing_fiber (E : Q32Legacy.MirrorEnvironment) [Finite E.Index]
    (hE : Q32Legacy.GeneralPosition E) (i j : E.Index) (hij : i ≠ j) (p : Q32Legacy.Plane)
    (hpi : p ∈ (E.mirror i).carrier) (hpj : p ∈ (E.mirror j).carrier) (q : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))] :
    ∃ r : ℝ, 0 < r ∧ ∃ g h : Q32Legacy.OrientedRigidMotion,
      g.apply 0 = p ∧ h.apply 0 = p ∧
      g.apply '' {z : ℂ | z.im = 0} = (E.mirror i).supportingLine ∧
      h.apply '' {z : ℂ | z.im = 0} = (E.mirror j).supportingLine ∧
      (E.mirror i).supportingLine ≠ (E.mirror j).supportingLine ∧
      E.mirrors ∩ Metric.ball p r =
        ((E.mirror i).supportingLine ∪ (E.mirror j).supportingLine) ∩ Metric.ball p r ∧
      (∀ ξ : Q32Legacy.IntrinsicCompletion (Q32Legacy.vacantComponent E q),
        Q32Legacy.intrinsicCompletionPosition (Q32Legacy.vacantComponent E q) ξ = p ↔
          ∃ a b : Bool,
            (Q32Legacy.crossingSector g h p r a b ∩ Q32Legacy.vacantComponent E q).Nonempty ∧
            Q32Legacy.crossingSector g h p r a b ⊆ Q32Legacy.vacantComponent E q ∧
            Q32Legacy.IsSideCompletionLimit (Q32Legacy.vacantComponent E q)
              (Q32Legacy.crossingSector g h p r a b) p ξ) ∧
      (∀ a b a' b' : Bool, (a,b) ≠ (a',b') →
        ∀ ξ η : Q32Legacy.IntrinsicCompletion (Q32Legacy.vacantComponent E q),
          (Q32Legacy.crossingSector g h p r a b ∩ Q32Legacy.vacantComponent E q).Nonempty →
          (Q32Legacy.crossingSector g h p r a' b' ∩ Q32Legacy.vacantComponent E q).Nonempty →
          Q32Legacy.IsSideCompletionLimit (Q32Legacy.vacantComponent E q)
            (Q32Legacy.crossingSector g h p r a b) p ξ →
          Q32Legacy.IsSideCompletionLimit (Q32Legacy.vacantComponent E q)
            (Q32Legacy.crossingSector g h p r a' b') p η → ξ ≠ η) := by
  obtain ⟨r, hr, g, h, hg, hh, hgl, hhl, hne, hmirror, hcover, hsectors, hdisj⟩ :=
    E.exists_crossing_sector_model hE i j hij p hpi hpj
  let U := vacantComponent E q
  have hsub (a b : Bool) : crossingSector g h p r a b ⊆ E.vacant ∩ Metric.ball p r := by
    rw [← hcover]
    intro z hz
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, hz⟩⟩
  have hproperties (a b : Bool) (hmeet : (crossingSector g h p r a b ∩ U).Nonempty) :
      crossingSector g h p r a b ⊆ U ∧
        ∀ z ∈ crossingSector g h p r a b,
          connectedComponentIn (U ∩ Metric.ball p r) z = crossingSector g h p r a b :=
    crossing_sector_in_component E p r _ (hsectors a b).2.2.1 (hsub a b)
      (hsectors a b).2.2.2 q hmeet
  have hcov : U ∩ Metric.ball p r ⊆ ⋃ a : Bool, ⋃ b : Bool, crossingSector g h p r a b := by
    rw [hcover]
    intro z hz
    exact ⟨vacantComponent_subset E q hz.1, hz.2⟩
  have hcc (a b : Bool) (z : ℂ) (hz : z ∈ crossingSector g h p r a b) (hzU : z ∈ U) :
      connectedComponentIn (U ∩ Metric.ball p r) z = crossingSector g h p r a b :=
    (hproperties a b ⟨z, hz, hzU⟩).2 z hz
  refine ⟨r, hr, g, h, hg, hh, hgl, hhl, hne, hmirror, ?_, ?_⟩
  · intro ξ
    constructor
    · intro hpos
      have hdense : ξ ∈ closure (Set.range (intrinsicCompletionInclusion U)) :=
        intrinsicCompletionInclusion_denseRange U ξ
      obtain ⟨z, hz, hzlim⟩ := mem_closure_iff_seq_limit.mp hdense
      choose x hx using hz
      have hξ : Tendsto (fun n => intrinsicCompletionInclusion U (x n)) atTop (nhds ξ) := by
        simpa only [hx] using hzlim
      have hpseq : Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (nhds p) := by
        have h := ((intrinsicCompletionPosition_continuous U).tendsto ξ).comp hξ
        have hpos' : intrinsicCompletionPosition U ξ = p := hpos
        rw [hpos'] at h
        simpa only [Function.comp_def, intrinsicCompletionPosition_inclusion] using h
      obtain ⟨a, b, hb⟩ := crossing_eventually_one_component U g h p r hr hcov hcc x ξ hpseq hξ
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
      let y : ℕ → IntrinsicDomain U := fun n => x (n + N)
      have hy (n : ℕ) : intrinsicDomainPosition U (y n) ∈ crossingSector g h p r a b :=
        hN (n + N) (Nat.le_add_left N n)
      have hypos : Tendsto (fun n => intrinsicDomainPosition U (y n)) atTop (nhds p) :=
        hpseq.comp (tendsto_add_atTop_nat N)
      have hyξ : Tendsto (fun n => intrinsicCompletionInclusion U (y n)) atTop (nhds ξ) :=
        hξ.comp (tendsto_add_atTop_nat N)
      have hmeet : (crossingSector g h p r a b ∩ U).Nonempty := ⟨_, hy 0, (y 0).point.property⟩
      have hSU := (hproperties a b hmeet).1
      obtain ⟨ζ, hζ⟩ := crossing_sector_completion U g h p r a b hg hh
        (hsectors a b).2.1 (hsectors a b).1 hSU
      obtain ⟨w, hw, hwp, hwζ, hwunique⟩ := hζ
      have hζy := hwunique y hy hypos
      have heq : ζ = ξ := tendsto_nhds_unique hζy hyξ
      subst ζ
      exact ⟨a, b, hmeet, hSU, w, hw, hwp, hwζ, hwunique⟩
    · rintro ⟨a, b, _, _, hlim⟩
      exact crossing_position_of_limit U _ p ξ hlim
  · intro a b a' b' hab ξ η hmeetS hmeetT hS hT
    obtain ⟨x, hx, hxp, hxξ, _⟩ := hS
    obtain ⟨y, hy, hyp, hyη, _⟩ := hT
    apply completion_ne_of_local_components_ne U x y ξ η p r hr hxp hyp hxξ hyη
    filter_upwards with n
    refine ⟨((hsub a b) (hx n)).2, ((hsub a' b') (hy n)).2, ?_⟩
    change connectedComponentIn (U ∩ Metric.ball p r) (intrinsicDomainPosition U (x n)) ≠
      connectedComponentIn (U ∩ Metric.ball p r) (intrinsicDomainPosition U (y n))
    rw [hcc a b _ (hx n) (x n).point.property,
      hcc a' b' _ (hy n) (y n).point.property]
    intro heq
    exact Set.disjoint_left.mp (hdisj a b a' b' hab) (hx n) (heq ▸ hx n)

end MirrorEnvironment

#print axioms Q32Legacy.crossingLinear
#print axioms Q32Legacy.crossing_centered_coordinate
#print axioms Q32Legacy.crossingRadialPoint
#print axioms Q32Legacy.crossing_radial_mem
#print axioms Q32Legacy.crossing_radial_tendsto
#print axioms Q32Legacy.crossing_sector_dist
#print axioms Q32Legacy.crossing_sector_cauchy
#print axioms Q32Legacy.crossing_sector_same_limit
#print axioms Q32Legacy.crossing_sector_completion
#print axioms Q32Legacy.crossing_sector_in_component
#print axioms Q32Legacy.crossing_eventually_one_component
#print axioms Q32Legacy.crossing_position_of_limit
#print axioms Q32Legacy.MirrorEnvironment.exists_crossing_fiber

end Q32Legacy
