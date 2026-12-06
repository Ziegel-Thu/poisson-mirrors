import FlatSupportConeMetric

/-!
# Removing the finitely many cone vertices preserves connectedness

The local input is the connected punctured polar half-ball. The global step
extends a clopen separation of the open regular part across the missing points.
Neither a flow nor an analytic vanishing conclusion is used.
-/

noncomputable section
open Set
open scoped NNReal Topology Classical

namespace Q32.FlatSurface.ParallelConnectivity

/-- A connected ambient space remains preconnected after removing points
whose punctured neighborhoods are preconnected and lie in the open remainder. -/
theorem preconnected_open_of_connected_punctured
    {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    (S : Set Y) (hS : IsOpen S)
    (hlocal : ∀ x ∉ S, ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧
      U \ {x} ⊆ S ∧ IsPreconnected (U \ {x})) :
    PreconnectedSpace S := by
  apply preconnectedSpace_iff_clopen.mpr
  intro A hA
  by_cases hne : A.Nonempty
  · right
    let U : Set Y := Subtype.val '' A
    let V : Set Y := Subtype.val '' Aᶜ
    have hU : IsOpen U := hS.isOpenMap_subtype_val A hA.isOpen
    have hV : IsOpen V := hS.isOpenMap_subtype_val Aᶜ hA.compl.isOpen
    have hUS : U ⊆ S := by
      rintro y ⟨a, ha, rfl⟩
      exact a.property
    have hUV : Disjoint U V := by
      apply Set.disjoint_left.mpr
      rintro y ⟨a, ha, rfl⟩ ⟨b, hb, heq⟩
      have hab : b = a := Subtype.ext heq
      exact hb (hab.symm ▸ ha)
    have hpre : (Subtype.val : S → Y) ⁻¹' closure U = A := by
      rw [← Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
        hA.isClosed.closure_eq]
    have hC : IsOpen (closure U) := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      by_cases hxS : x ∈ S
      · have hxA : (⟨x, hxS⟩ : S) ∈ A := by
          rw [← hpre]
          exact hx
        have hxU : x ∈ U := ⟨⟨x, hxS⟩, hxA, rfl⟩
        exact Filter.mem_of_superset (hU.mem_nhds hxU) subset_closure
      · obtain ⟨N, hN, hxN, hNS, hNconn⟩ := hlocal x hxS
        obtain ⟨y, hyN, hyU⟩ := (mem_closure_iff.mp hx) N hN hxN
        have hyx : y ≠ x := fun heq => hxS (heq ▸ hUS hyU)
        have hNE : (N \ {x} ∩ U).Nonempty :=
          ⟨y, ⟨hyN, by simpa only [Set.mem_singleton_iff] using hyx⟩, hyU⟩
        have hcover : N \ {x} ⊆ U ∪ V := by
          intro y hy
          have hyS : y ∈ S := hNS hy
          by_cases hyA : (⟨y, hyS⟩ : S) ∈ A
          · exact Or.inl ⟨⟨y, hyS⟩, hyA, rfl⟩
          · exact Or.inr ⟨⟨y, hyS⟩, hyA, rfl⟩
        have hNU := hNconn.subset_left_of_subset_union hU hV hUV hcover hNE
        apply Filter.mem_of_superset (hN.mem_nhds hxN)
        intro y hy
        by_cases hyx : y = x
        · simpa only [hyx] using hx
        · exact subset_closure (hNU ⟨hy, by simpa only [Set.mem_singleton_iff] using hyx⟩)
    have hUne : U.Nonempty := hne.image _
    have hclosure : closure U = Set.univ :=
      (show IsClopen (closure U) from ⟨isClosed_closure, hC⟩).eq_univ
        (hUne.mono subset_closure)
    rw [← hpre, hclosure]
    exact Set.preimage_univ
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  {p : {x : X // x ∈ sing}}

/-- The actual cone model, with its given exact distance, has a connected
punctured half-ball; positive radii and all angles give a connected rectangle. -/
theorem punctured_cone_halfBall_preconnected (N : ConeBall X sing p) :
    IsPreconnected (Metric.ball p.val (N.radius / 2) \ {p.val}) := by
  let A : Set (ℝ × ℝ) := Set.Ioo 0 (N.radius / 2) ×ˢ Set.Icc 0 N.angle
  let inclusion : A → coneHalfRectangle N := fun u =>
    ⟨u.val, ⟨⟨u.property.1.1.le, u.property.1.2.le⟩, u.property.2⟩⟩
  let f : A → X := fun u => coneHalfParameter N (inclusion u)
  have hi : Continuous inclusion := by
    fun_prop
  have hf : Continuous f := (coneHalfParameter_lipschitz N).continuous.comp hi
  have hdist (u : coneHalfRectangle N) :
      dist (coneHalfParameter N u) p.val = u.val.1 := by
    change dist (N.model.symm (coneHalfPolarPoint N u)).val p.val = _
    rw [← coneBall_model_radius N, Equiv.apply_symm_apply]
    rfl
  have hrange : Set.range f = Metric.ball p.val (N.radius / 2) \ {p.val} := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      have hdu : dist (f u) p.val = u.val.1 := hdist (inclusion u)
      refine ⟨?_, ?_⟩
      · change dist (f u) p.val < N.radius / 2
        rw [hdu]
        exact u.property.1.2
      · have hneq : f u ≠ p.val := dist_pos.mp (by rw [hdu]; exact u.property.1.1)
        simpa only [Set.mem_singleton_iff] using hneq
    · intro hy
      obtain ⟨u, hu⟩ := coneHalfParameter_covers N hy.1
      have hneq : y ≠ p.val := by simpa only [Set.mem_singleton_iff] using hy.2
      have hpos : 0 < u.val.1 := by
        rw [← hdist u, hu]
        exact dist_pos.mpr hneq
      have hlt : u.val.1 < N.radius / 2 := by
        rw [← hdist u, hu]
        exact hy.1
      let v : A := ⟨u.val, ⟨⟨hpos, hlt⟩, u.property.2⟩⟩
      exact ⟨v, hu⟩
  have hA : IsPreconnected A := isPreconnected_Ioo.prod isPreconnected_Icc
  letI : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hA
  rw [← hrange]
  exact isPreconnected_range hf

variable [ChartedSpace Plane (RegularPart X sing)]

/-- The regular part of the actual completed cone surface is connected. -/
theorem regular_connected (surface : EuclideanConeSurface X sing) :
    ConnectedSpace (RegularPart X sing) := by
  letI : ConnectedSpace X := surface.connected
  have hS : IsOpen {x : X | x ∉ sing} :=
    sing.finite_toSet.isClosed.isOpen_compl
  have hpre : PreconnectedSpace (RegularPart X sing) := by
    apply preconnected_open_of_connected_punctured {x : X | x ∉ sing} hS
    intro x hx
    have hxs : x ∈ sing := by simpa only [Set.mem_setOf_eq, not_not] using hx
    let N := surface.cone ⟨x, hxs⟩
    refine ⟨Metric.ball x (N.radius / 2), Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos N.radius_pos), ?_,
      punctured_cone_halfBall_preconnected N⟩
    intro y hy hys
    have hfull : y ∈ Metric.ball x N.radius :=
      lt_trans hy.1 (half_lt_self N.radius_pos)
    have heq : y = x := (N.isolated y hfull).mp hys
    exact hy.2 (by simpa only [heq] using (Set.mem_singleton x))
  exact { toPreconnectedSpace := hpre
          toNonempty := ⟨(surface.ends.chart ⟨0, surface.ends.count_pos⟩).symm 0⟩ }

#print axioms regular_connected
#print axioms preconnected_open_of_connected_punctured
#print axioms punctured_cone_halfBall_preconnected

end Q32.FlatSurface.ParallelConnectivity
