import Q32AuxDiskArea

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Q32.FlatSurface.FourierParallel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

def phaseAuxDom (h : OrientedFlatAtlas M) (c : AuxFlatChart M) :
    Set (DirectionBundle h) := {q | directionProj h q ∈ c.val.source}

def phaseOldDom (h : OrientedFlatAtlas M) (e : DirectionChart M) :
    Set (DirectionBundle h) := {q | directionProj h q ∈ e.val.source}

def auxPhaseCoord (h : OrientedFlatAtlas M) (c : AuxFlatChart M)
    (q : phaseAuxDom h c) : Plane × Direction :=
  let w := auxDirectionEquiv h c q
  (c.val w.1.val,w.2)

def oldPhaseCoord (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (q : phaseOldDom h e) : Plane × Direction :=
  parallelChartProductMap e (directionLocalEquiv h e q)

theorem auxPhaseCoord_continuous (h : OrientedFlatAtlas M) (c : AuxFlatChart M) :
    Continuous (auxPhaseCoord h c) :=
  ((c.val.continuousOn.restrict.comp continuous_fst).prodMk continuous_snd).comp
    (auxDirectionEquiv_continuous h c)

/-- The oriented auxiliary disk coordinates form a measurable embedding. -/
theorem auxPhaseCoord_measurableEmbedding (h : OrientedFlatAtlas M) (c : AuxFlatChart M) :
    MeasurableEmbedding (auxPhaseCoord h c) := by
  exact (c.val.isOpenEmbedding_restrict.measurableEmbedding.prodMap
    MeasurableEmbedding.id).comp (auxDirectionHomeomorph h c).toMeasurableEquiv.measurableEmbedding

#print axioms auxPhaseCoord_measurableEmbedding

theorem oldPhaseCoord_continuous (h : OrientedFlatAtlas M) (e : DirectionChart M) :
    Continuous (oldPhaseCoord h e) :=
  ((e.val.continuousOn.restrict.comp continuous_fst).prodMk continuous_snd).comp
    (directionLocalEquiv_continuous h e)

theorem oldPhaseCoord_measurePreserving (h : OrientedFlatAtlas M)
    (μ : FlatMeasures h) (e : DirectionChart M) :
    MeasurePreserving (oldPhaseCoord h e)
      (μ.liouville.comap (Subtype.val : phaseOldDom h e → DirectionBundle h))
      (((volume : Measure Plane).restrict e.val.target).prod angleHaar) := by
  let P := parallelChartProductMap_measurePreserving h μ e
  have he : MeasurableEmbedding (Subtype.val : phaseOldDom h e → DirectionBundle h) :=
    MeasurableEmbedding.subtype_coe (isOpen_directionProj_source h e).measurableSet
  have hmap : Measure.map (Subtype.val : phaseOldDom h e → DirectionBundle h)
      (μ.liouville.comap (Subtype.val : phaseOldDom h e → DirectionBundle h)) =
      μ.liouville.restrict (phaseOldDom h e) :=
    map_comap_subtype_coe (isOpen_directionProj_source h e).measurableSet μ.liouville
  let ν := (μ.area.comap (Subtype.val : e.val.source → M)).prod angleHaar
  have hi : MeasurePreserving (directionLocalMk h e) ν
      (μ.liouville.comap (Subtype.val : phaseOldDom h e → DirectionBundle h)) := by
    refine ⟨(directionLocalMk_continuous h e).measurable, ?_⟩
    apply he.map_injective
    calc
      _ = Measure.map (directionChartMap h e) ν :=
        Measure.map_map (g := (Subtype.val : phaseOldDom h e → DirectionBundle h))
          (f := directionLocalMk h e) he.measurable (directionLocalMk_continuous h e).measurable
      _ = μ.liouville.restrict (phaseOldDom h e) := (μ.liouville_chart e).symm
      _ = _ := hmap.symm
  have hd : MeasurePreserving (directionLocalEquiv h e)
      (μ.liouville.comap (Subtype.val : phaseOldDom h e → DirectionBundle h)) ν := by
    refine ⟨(directionLocalEquiv_continuous h e).measurable, ?_⟩
    rw [← hi.map_eq, Measure.map_map (directionLocalEquiv_continuous h e).measurable hi.measurable]
    have hcomp : directionLocalEquiv h e ∘ directionLocalMk h e = id :=
      funext fun x => (directionLocalEquiv h e).apply_symm_apply x
    rw [hcomp,Measure.map_id]
  exact P.comp hd

/-- On a position neighborhood the old coordinates equal aux coordinates
followed by a single product rigid motion. -/
theorem auxPhaseCoord_to_old_germ (h : OrientedFlatAtlas M)
    (c : AuxFlatChart M) (e : DirectionChart M) (q : phaseAuxDom h c)
    (hq : directionProj h q.val ∈ e.val.source)
    (W : Set Plane) (hW : IsOpen W) (hWs : W ⊆ (c.val.symm.trans e.val).source)
    (A : OrientedRigidMotion) (hA : EqOn (c.val.symm.trans e.val) A.apply W)
    (hqW : c.val (directionProj h q.val) ∈ W) :
    oldPhaseCoord h e ⟨q.val,hq⟩ =
      (A.apply (auxPhaseCoord h c q).1,(auxPhaseCoord h c q).2 + A.angle) := by
  have hnormal : auxDiskMotion c e (directionProj h q.val) q.property hq = A :=
    flatLocalMotion_eq_of_local (c.property e) _ _ hW hqW hA
  apply Prod.ext
  · change e.val (directionLocalEquiv h e ⟨q.val,hq⟩).1.val =
      A.apply (c.val (auxDirectionEquiv h c q).1.val)
    rw [directionLocalEquiv_base h e, auxDirectionEquiv_base h c, ← hnormal,
      auxDiskMotion_apply]
  · change (directionLocalEquiv h e ⟨q.val,hq⟩).2 = (auxDirectionEquiv h c q).2 + A.angle
    rw [auxDirectionEquiv_apply_old h c e q hq, hnormal, sub_add_cancel]

private def extendPhaseCoord (h : OrientedFlatAtlas M) (D : Set (DirectionBundle h))
    (f : D → Plane × Direction) (q : DirectionBundle h) : Plane × Direction := by
  classical
  exact if hq : q ∈ D then f ⟨q,hq⟩ else (0,0)

private theorem extendPhaseCoord_apply (h : OrientedFlatAtlas M) (D : Set (DirectionBundle h))
    (f : D → Plane × Direction) (q : DirectionBundle h) (hq : q ∈ D) :
    extendPhaseCoord h D f q = f ⟨q,hq⟩ := by simp [extendPhaseCoord,hq]

private theorem extendPhaseCoord_measurable (h : OrientedFlatAtlas M)
    (D : Set (DirectionBundle h)) (hD : MeasurableSet D)
    (f : D → Plane × Direction) (hf : Measurable f) :
    Measurable (extendPhaseCoord h D f) := by
  classical
  exact hf.dite (g := fun _ => (0,0)) measurable_const hD

private theorem extendPhaseCoord_map (h : OrientedFlatAtlas M)
    (D : Set (DirectionBundle h)) (hD : MeasurableSet D) (μ : Measure (DirectionBundle h))
    (f : D → Plane × Direction) (hf : Measurable f) :
    Measure.map (extendPhaseCoord h D f) (μ.restrict D) =
      Measure.map f (μ.comap (Subtype.val : D → DirectionBundle h)) := by
  rw [← map_comap_subtype_coe hD μ, Measure.map_map (extendPhaseCoord_measurable h D hD f hf)
    measurable_subtype_coe]
  congr 1
  funext x
  exact extendPhaseCoord_apply h D f x.val x.property

private theorem oldPhaseCoord_first (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (q : phaseOldDom h e) : (oldPhaseCoord h e q).1 = e.val (directionProj h q.val) := by
  change e.val (directionLocalEquiv h e q).1.val = _
  rw [directionLocalEquiv_base]

private theorem auxPhaseCoord_first (h : OrientedFlatAtlas M) (c : AuxFlatChart M)
    (q : phaseAuxDom h c) : (auxPhaseCoord h c q).1 = c.val (directionProj h q.val) := by
  change c.val (auxDirectionEquiv h c q).1.val = _
  rw [auxDirectionEquiv_base]

theorem auxPhaseCoord_restrict_germ (h : OrientedFlatAtlas M) (μ : FlatMeasures h)
    (c : AuxFlatChart M) (e : DirectionChart M) (W : Set Plane) (hW : IsOpen W)
    (hWs : W ⊆ (c.val.symm.trans e.val).source)
    (A : OrientedRigidMotion) (hA : EqOn (c.val.symm.trans e.val) A.apply W) :
    (Measure.map (extendPhaseCoord h (phaseAuxDom h c) (auxPhaseCoord h c))
      (μ.liouville.restrict (phaseAuxDom h c))).restrict (W ×ˢ univ) =
      ((volume : Measure Plane).prod angleHaar).restrict (W ×ˢ univ) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  letI : IsProbabilityMeasure angleHaar := by
    change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
    infer_instance
  let D := phaseAuxDom h c
  let E := phaseOldDom h e
  let f := extendPhaseCoord h D (auxPhaseCoord h c)
  let g := extendPhaseCoord h E (oldPhaseCoord h e)
  let ν := (volume : Measure Plane).prod angleHaar
  let V := A.apply '' W
  let T (w : Plane × Direction) := (A.apply w.1, w.2 + A.angle)
  have hD : MeasurableSet D := (c.val.open_source.preimage (directionProj_continuous h)).measurableSet
  have hE : MeasurableSet E := (isOpen_directionProj_source h e).measurableSet
  have hV : IsOpen V := A.toIsometryEquiv.toHomeomorph.isOpenMap _ hW
  have hf := extendPhaseCoord_measurable h D hD _ (auxPhaseCoord_continuous h c).measurable
  have hg := extendPhaseCoord_measurable h E hE _ (oldPhaseCoord_continuous h e).measurable
  have hShift : MeasurableEmbedding (fun θ : Direction => θ + A.angle) :=
    (Homeomorph.addRight A.angle).toMeasurableEquiv.measurableEmbedding
  have hT : MeasurableEmbedding T :=
    (A.toIsometryEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding).prodMap hShift
  have hVW : T ⁻¹' (V ×ˢ (univ : Set Direction)) = W ×ˢ univ := by
    ext x
    simp only [mem_preimage, mem_prod, mem_univ, and_true, T]
    change x.1 ∈ A.apply ⁻¹' (A.apply '' W) ↔ x.1 ∈ W
    rw [A.isometry.injective.preimage_image W]
  have haux : f ⁻¹' (W ×ˢ (univ : Set Direction)) ∩ D =
      directionProj h ⁻¹' (c.val.source ∩ c.val ⁻¹' W) := by
    ext q
    change ((f q).1 ∈ W ∧ True) ∧ q ∈ D ↔ _
    constructor
    · rintro ⟨⟨hqW,_⟩,hq⟩
      rw [show f q = _ from extendPhaseCoord_apply h D _ q hq, auxPhaseCoord_first h c] at hqW
      exact ⟨hq,hqW⟩
    · rintro ⟨hq,hqW⟩
      exact ⟨⟨by rwa [show f q = _ from extendPhaseCoord_apply h D _ q hq, auxPhaseCoord_first h c],trivial⟩,hq⟩
  have hold : g ⁻¹' (V ×ˢ (univ : Set Direction)) ∩ E =
      directionProj h ⁻¹' (e.val.source ∩ e.val ⁻¹' V) := by
    ext q
    change ((g q).1 ∈ V ∧ True) ∧ q ∈ E ↔ _
    constructor
    · rintro ⟨⟨hqV,_⟩,hq⟩
      rw [show g q = _ from extendPhaseCoord_apply h E _ q hq, oldPhaseCoord_first h e] at hqV
      exact ⟨hq,hqV⟩
    · rintro ⟨hq,hqV⟩
      exact ⟨⟨by rwa [show g q = _ from extendPhaseCoord_apply h E _ q hq, oldPhaseCoord_first h e],trivial⟩,hq⟩
  have hDE := haux.trans ((congrArg (fun S => directionProj h ⁻¹' S)
    (auxDisk_openGerm_preimage c e W hWs A hA)).trans hold.symm)
  have hcompat : ∀ q ∈ f ⁻¹' (W ×ˢ (univ : Set Direction)) ∩ D, T (f q) = g q := by
    intro q hq
    have hd : q ∈ D := hq.2
    have he : q ∈ E := (hDE ▸ hq).2
    have hqW : c.val (directionProj h q) ∈ W := (haux ▸ hq).2
    change T (extendPhaseCoord h D _ q) = extendPhaseCoord h E _ q
    rw [extendPhaseCoord_apply h D _ q hd, extendPhaseCoord_apply h E _ q he]
    exact (auxPhaseCoord_to_old_germ h c e ⟨q,hd⟩ he W hW hWs A hA hqW).symm
  apply map_restrict_germ_change μ.liouville ν D E (W ×ˢ univ) (V ×ˢ univ)
    f g hf hg (hW.measurableSet.prod MeasurableSet.univ) (hV.measurableSet.prod MeasurableSet.univ)
    hD T hT (auxRigid_product_measurePreserving A) hVW hDE hcompat
  change (Measure.map (extendPhaseCoord h E (oldPhaseCoord h e))
    (μ.liouville.restrict E)).restrict _ = _
  have hVe : V ⊆ e.val.target := by
    rintro w ⟨z,hz,rfl⟩
    rw [← hA hz]
    exact e.val.map_source (hWs hz).2
  rw [extendPhaseCoord_map h E hE _ _ (oldPhaseCoord_continuous h e).measurable,
    (oldPhaseCoord_measurePreserving h μ e).map_eq,
    ← Measure.restrict_prod_eq_prod_univ (μ := (volume : Measure Plane).restrict e.val.target)
      (ν := angleHaar) V,
    Measure.restrict_restrict hV.measurableSet, inter_eq_left.mpr hVe,
    Measure.restrict_prod_eq_prod_univ]

/-- Actual production Liouville on the aux disk descends to the product of
plane volume and normalized angular measure. -/
theorem auxPhaseCoord_measurePreserving (h : OrientedFlatAtlas M)
    (μ : FlatMeasures h) (c : AuxFlatChart M) :
    MeasurePreserving (auxPhaseCoord h c)
      (μ.liouville.comap (Subtype.val : phaseAuxDom h c → DirectionBundle h))
      (((volume : Measure Plane).restrict c.val.target).prod angleHaar) := by
  classical
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  letI : IsProbabilityMeasure angleHaar := by
    change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
    infer_instance
  let D := phaseAuxDom h c
  let C := c.val.target
  let L : Set (Plane × Direction) := C ×ˢ univ
  let f := extendPhaseCoord h D (auxPhaseCoord h c)
  let ν := Measure.map f (μ.liouville.restrict D)
  let ζ := (volume : Measure Plane).prod angleHaar
  let η := ζ.restrict L
  have hD : MeasurableSet D := (c.val.open_source.preimage (directionProj_continuous h)).measurableSet
  have hL : MeasurableSet L := c.val.open_target.measurableSet.prod MeasurableSet.univ
  have hf := extendPhaseCoord_measurable h D hD _ (auxPhaseCoord_continuous h c).measurable
  have hg (z : C) : ∃ W : Set Plane, IsOpen W ∧ z.val ∈ W ∧ W ⊆ C ∧
      ν.restrict (W ×ˢ univ) = η.restrict (W ×ˢ univ) := by
    let p := c.val.symm z.val
    let e : DirectionChart M := ⟨chartAt Plane p, chart_mem_atlas _ _⟩
    have he : p ∈ e.val.source := mem_chart_source _ _
    have hz : z.val ∈ (c.val.symm.trans e.val).source := ⟨z.property,he⟩
    obtain ⟨W,hW,hzW,hWs,A,hA⟩ := c.property e z.val hz
    have hsub : W ⊆ C := fun _ hw => (hWs hw).1
    refine ⟨W,hW,hzW,hsub,?_⟩
    have hh := auxPhaseCoord_restrict_germ h μ c e W hW hWs A hA
    change ν.restrict (W ×ˢ univ) = (ζ.restrict L).restrict (W ×ˢ univ)
    rw [Measure.restrict_restrict (hW.measurableSet.prod MeasurableSet.univ),
      inter_eq_left.mpr (prod_mono hsub subset_rfl)]
    exact hh
  choose W hW hzW hWC hν using hg
  have hC : (⋃ z, W z) = C := subset_antisymm (iUnion_subset hWC) (fun z hz => mem_iUnion.mpr
    ⟨⟨z,hz⟩,hzW ⟨z,hz⟩⟩)
  obtain ⟨I,hI,hu⟩ := TopologicalSpace.isOpen_iUnion_countable W hW
  have hcover : (⋃ z ∈ I, W z ×ˢ (univ : Set Direction)) = L := by
    ext w
    simp only [L, mem_iUnion, mem_prod, mem_univ, and_true]
    have hh : w.1 ∈ (⋃ z ∈ I, W z) ↔ w.1 ∈ C := by rw [hu,hC]
    simpa only [mem_iUnion] using hh
  have hνL : ν.restrict L = ν := by
    change (Measure.map f (μ.liouville.restrict D)).restrict L = _
    rw [Measure.restrict_map hf hL]
    have hr : (μ.liouville.restrict D).restrict (f ⁻¹' L) = μ.liouville.restrict D := by
      apply Measure.restrict_eq_self_of_ae_mem
      filter_upwards [ae_restrict_mem hD] with q hq
      change (f q).1 ∈ C ∧ True
      refine ⟨?_,trivial⟩
      rw [show f q = _ from extendPhaseCoord_apply h D _ q hq, auxPhaseCoord_first h c]
      exact c.val.map_source hq
    rw [hr]
  have hηL : η.restrict L = η := by
    change (ζ.restrict L).restrict L = _
    rw [Measure.restrict_restrict hL, inter_self]
  have hres := (Measure.restrict_biUnion_congr (μ := ν) (ν := η) hI).mpr (fun z _ => hν z)
  rw [hcover,hνL,hηL] at hres
  refine ⟨(auxPhaseCoord_continuous h c).measurable, ?_⟩
  have hmap := extendPhaseCoord_map h D hD μ.liouville (auxPhaseCoord h c)
    (auxPhaseCoord_continuous h c).measurable
  change ν = _ at hmap
  rw [← hmap, hres]
  exact (Measure.restrict_prod_eq_prod_univ C).symm

#print axioms auxPhaseCoord_measurePreserving
#print axioms auxPhaseCoord_restrict_germ
#print axioms oldPhaseCoord_measurePreserving
#print axioms auxPhaseCoord_to_old_germ
end Q32.FlatSurface.FourierParallel
