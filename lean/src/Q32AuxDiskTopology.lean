import Q32AuxDiskDirection

noncomputable section
open Set Filter
open scoped Topology
namespace Q32.FlatSurface.FourierParallel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

theorem auxMotion_base_open_germ (c : AuxFlatChart M) (e : DirectionChart M)
    (x : M) (hc : x ∈ c.val.source) (he : x ∈ e.val.source) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, y ∈ c.val.source ∧ y ∈ e.val.source) ∧
      ∀ y (hy : y ∈ U) (hcy : y ∈ c.val.source) (hey : y ∈ e.val.source),
        auxDiskMotion c e y hcy hey = auxDiskMotion c e x hc he := by
  obtain ⟨W,hW,hxW,hWs,hf⟩ := auxDiskMotion_spec c e x hc he
  let V := c.val.source ∩ c.val ⁻¹' W
  refine ⟨V,c.val.isOpen_inter_preimage hW,⟨hc,hxW⟩,?_,?_⟩
  · intro y hy
    have hh := hWs hy.2
    have hsc : c.val.symm (c.val y) ∈ e.val.source := hh.2
    exact ⟨hy.1, c.val.left_inv hy.1 ▸ hsc⟩
  · intro y hy hcy hey
    exact flatLocalMotion_eq_of_local (c.property e) _ _ hW hy.2 hf

theorem auxDirectionMap_continuous (h : OrientedFlatAtlas M) (c : AuxFlatChart M) :
    Continuous (auxDirectionMap h c) := by
  suffices hf : Continuous (fun q : c.val.source × Real.Angle => auxDirectionMk h c q.1 q.2) from
    hf.subtype_mk _
  rw [continuous_iff_continuousAt]
  intro q
  let e : DirectionChart M := ⟨chartAt Plane q.1.val, chart_mem_atlas _ _⟩
  have he : q.1.val ∈ e.val.source := mem_chart_source _ _
  obtain ⟨U,hU,hqU,hsub,hA⟩ := auxMotion_base_open_germ c e q.1.val q.1.property he
  let A := (auxDiskMotion c e q.1.val q.1.property he).angle
  let S : Set (c.val.source × Real.Angle) := (fun w => w.1.val) ⁻¹' U
  have hS : IsOpen S := hU.preimage (continuous_subtype_val.comp continuous_fst)
  have hqS : q ∈ S := hqU
  let emb (w : S) : e.val.source × Real.Angle :=
    (⟨w.val.1.val, (hsub _ w.property).2⟩, w.val.2 + A)
  have hemb : Continuous emb := by
    apply Continuous.prodMk
    · exact (((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).subtype_mk _)
    · exact (continuous_snd.comp continuous_subtype_val).add continuous_const
  have hcont : ContinuousOn (fun q : c.val.source × Real.Angle =>
      auxDirectionMk h c q.1 q.2) S := by
    apply continuousOn_iff_continuous_restrict.mpr
    convert (directionChartMap_continuous h e).comp hemb using 1
    funext w
    have hw := (hsub _ w.property).2
    change auxDirectionMk h c w.val.1 w.val.2 = directionMk h e w.val.1.val hw (w.val.2 + A)
    rw [auxDirectionMk_eq_old h c w.val.1 w.val.2 e hw,
      hA _ w.property w.val.1.property hw]
  exact (hcont q hqS).continuousAt (hS.mem_nhds hqS)

private theorem auxDiskMotion_congr_point (c : AuxFlatChart M) (e : DirectionChart M)
    {x y : M} (h : x = y) (hcx : x ∈ c.val.source) (hex : x ∈ e.val.source)
    (hcy : y ∈ c.val.source) (hey : y ∈ e.val.source) :
    auxDiskMotion c e x hcx hex = auxDiskMotion c e y hcy hey := by
  subst y
  rfl

theorem auxDirectionEquiv_apply_old (h : OrientedFlatAtlas M)
    (c : AuxFlatChart M) (e : DirectionChart M)
    (q : {q : DirectionBundle h // directionProj h q ∈ c.val.source})
    (he : directionProj h q.val ∈ e.val.source) :
    let w := directionLocalEquiv h e ⟨q.val,he⟩
    (auxDirectionEquiv h c q).2 =
      w.2 - (auxDiskMotion c e (directionProj h q.val) q.property he).angle := by
  let x := auxDirectionEquiv h c q
  have hxb : x.1.val = directionProj h q.val := auxDirectionEquiv_base h c q
  have hm : auxDirectionMap h c x = q := (auxDirectionEquiv h c).symm_apply_apply q
  have hp : x.1.val ∈ e.val.source := hxb.symm ▸ he
  have hh : directionMk h e x.1.val hp (x.2 + (auxDiskMotion c e x.1.val x.1.property hp).angle)
      = q.val :=
    (auxDirectionMk_eq_old h c x.1 x.2 e hp).symm.trans (congrArg Subtype.val hm)
  have hrep : (⟨q.val,he⟩ : {q : DirectionBundle h // directionProj h q ∈ e.val.source}) =
      ⟨directionMk h e x.1.val hp (x.2 + (auxDiskMotion c e x.1.val x.1.property hp).angle),
        by simpa using hp⟩ := Subtype.ext hh.symm
  dsimp only
  rw [hrep, directionLocalEquiv_mk]
  change x.2 = x.2 + (auxDiskMotion c e x.1.val x.1.property hp).angle -
    (auxDiskMotion c e (directionProj h q.val) q.property he).angle
  have hA : auxDiskMotion c e x.1.val x.1.property hp =
      auxDiskMotion c e (directionProj h q.val) q.property he :=
    auxDiskMotion_congr_point c e hxb x.1.property hp q.property he
  rw [hA, add_sub_cancel_right]

theorem auxDirectionEquiv_continuous (h : OrientedFlatAtlas M) (c : AuxFlatChart M) :
    Continuous (auxDirectionEquiv h c) := by
  rw [continuous_iff_continuousAt]
  intro q
  let Q := {q : DirectionBundle h // directionProj h q ∈ c.val.source}
  let p := directionProj h q.val
  let e : DirectionChart M := ⟨chartAt Plane p, chart_mem_atlas _ _⟩
  have he : p ∈ e.val.source := mem_chart_source _ _
  obtain ⟨U,hU,hqU,hsub,hA⟩ := auxMotion_base_open_germ c e p q.property he
  let S : Set Q := (fun w => directionProj h w.val) ⁻¹' U
  let a := (auxDiskMotion c e p q.property he).angle
  have hS : IsOpen S := hU.preimage ((directionProj_continuous h).comp continuous_subtype_val)
  have hqS : q ∈ S := hqU
  let old (w : S) : {q : DirectionBundle h // directionProj h q ∈ e.val.source} :=
    ⟨w.val.val,(hsub _ w.property).2⟩
  have hold : Continuous old := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let rep (w : S) : c.val.source × Real.Angle :=
    (⟨directionProj h w.val.val, w.val.property⟩,
      (directionLocalEquiv h e (old w)).2 - a)
  have hrep : Continuous rep := by
    apply Continuous.prodMk
    · exact (((directionProj_continuous h).comp continuous_subtype_val).comp
        continuous_subtype_val).subtype_mk _
    · exact (continuous_snd.comp ((directionLocalEquiv_continuous h e).comp hold)).sub
        continuous_const
  have hcont : ContinuousOn (auxDirectionEquiv h c) S := by
    apply continuousOn_iff_continuous_restrict.mpr
    convert hrep using 1
    funext w
    apply Prod.ext
    · exact Subtype.ext (auxDirectionEquiv_base h c w.val)
    · have hwe := (hsub _ w.property).2
      change (auxDirectionEquiv h c w.val).2 = (rep w).2
      rw [auxDirectionEquiv_apply_old h c e w.val hwe]
      change _ - (auxDiskMotion c e (directionProj h w.val.val) w.val.property hwe).angle = _
      rw [hA _ w.property w.val.property hwe]
  exact (hcont q hqS).continuousAt (hS.mem_nhds hqS)

def auxDirectionHomeomorph (h : OrientedFlatAtlas M) (c : AuxFlatChart M) :
    {q : DirectionBundle h // directionProj h q ∈ c.val.source} ≃ₜ
      (c.val.source × Real.Angle) where
  toEquiv := auxDirectionEquiv h c
  continuous_toFun := auxDirectionEquiv_continuous h c
  continuous_invFun := auxDirectionMap_continuous h c

#print axioms auxDirectionHomeomorph
#print axioms auxMotion_base_open_germ
#print axioms auxDirectionMap_continuous
#print axioms auxDirectionEquiv_apply_old
end Q32.FlatSurface.FourierParallel
