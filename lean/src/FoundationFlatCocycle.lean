import FoundationFlatAtlas

/-! Genuine local parameters for the oriented flat atlas. -/

noncomputable section
open Set
namespace Q32Legacy

 theorem OrientedRigidMotion.eq_of_eqOn_nonempty_open
    (g h : OrientedRigidMotion) {U : Set Plane}
    (hU : IsOpen U) (hne : U.Nonempty) (heq : Set.EqOn g.apply h.apply U) :
    g = h := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, hyx⟩ := (preperfect_iff_nhds.mp hU.preperfect) x hx U (hU.mem_nhds hx)
  have h₁ := heq hx
  have h₂ := heq hy.1
  change (g.rotation : ℂ) * x + g.translation = (h.rotation : ℂ) * x + h.translation at h₁
  change (g.rotation : ℂ) * y + g.translation = (h.rotation : ℂ) * y + h.translation at h₂
  have hp : ((g.rotation : ℂ) - (h.rotation : ℂ)) * (y - x) = 0 := by
    linear_combination h₂ - h₁
  have hr : (g.rotation : ℂ) = (h.rotation : ℂ) := by
    have := (mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hyx)
    exact sub_eq_zero.mp this
  have hc : g.rotation = h.rotation := Subtype.ext hr
  have ha : g.angle = h.angle := by
    have hh := congrArg (fun z : Circle => (Complex.arg (z : ℂ) : Real.Angle)) hc
    simpa [OrientedRigidMotion.rotation] using hh
  have ht : g.translation = h.translation := by
    rw [hr] at h₁
    exact add_left_cancel h₁
  cases g
  cases h
  simp_all

private theorem exists_local_motion {f : Plane → Plane} {s : Set Plane}
    (hf : LocallyOrientedRigid f s) (x : s) :
    ∃ a : OrientedRigidMotion, ∃ U : Set Plane, IsOpen U ∧ x.1 ∈ U ∧ U ⊆ s ∧
      Set.EqOn f a.apply U := by
  obtain ⟨U, hU, hxU, hUs, a, ha⟩ := hf x x.2
  exact ⟨a, U, hU, hxU, hUs, ha⟩

noncomputable def flatLocalMotion {f : Plane → Plane} {s : Set Plane}
    (hf : LocallyOrientedRigid f s) (x : s) : OrientedRigidMotion :=
  Classical.choose (exists_local_motion hf x)

theorem flatLocalMotion_spec {f : Plane → Plane} {s : Set Plane}
    (hf : LocallyOrientedRigid f s) (x : s) :
    ∃ U : Set Plane, IsOpen U ∧ x.1 ∈ U ∧ U ⊆ s ∧
      Set.EqOn f (flatLocalMotion hf x).apply U :=
  Classical.choose_spec (exists_local_motion hf x)

theorem flatLocalMotion_eq_of_local {f : Plane → Plane} {s : Set Plane}
    (hf : LocallyOrientedRigid f s) (x : s) (a : OrientedRigidMotion)
    {U : Set Plane} (hU : IsOpen U) (hxU : x.1 ∈ U)
    (ha : Set.EqOn f a.apply U) : flatLocalMotion hf x = a := by
  obtain ⟨V, hV, hxV, hVs, hv⟩ := flatLocalMotion_spec hf x
  apply OrientedRigidMotion.eq_of_eqOn_nonempty_open _ _ (hV.inter hU) ⟨x, hxV, hxU⟩
  intro y hy
  exact (hv hy.1).symm.trans (ha hy.2)

theorem flatLocalMotion_isLocallyConstant {f : Plane → Plane} {s : Set Plane}
    (hf : LocallyOrientedRigid f s) : IsLocallyConstant (flatLocalMotion hf) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  obtain ⟨U, hU, hxU, hUs, ha⟩ := flatLocalMotion_spec hf x
  refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hxU, ?_⟩
  intro y hy
  exact flatLocalMotion_eq_of_local hf y _ hU hy ha

theorem flatLocalAngle_isLocallyConstant {f : Plane → Plane} {s : Set Plane}
    (hf : LocallyOrientedRigid f s) :
    IsLocallyConstant (fun x : s => (flatLocalMotion hf x).angle) :=
  (flatLocalMotion_isLocallyConstant hf).comp OrientedRigidMotion.angle

theorem flatLocalMotion_comp {f g : Plane → Plane} {s t : Set Plane}
    (hf : LocallyOrientedRigid f s) (hg : LocallyOrientedRigid g t)
    (x : s) (hxt : f x.1 ∈ t) :
    flatLocalMotion (hf.comp hg) ⟨x.1, x.2, hxt⟩ =
      (flatLocalMotion hg ⟨f x.1, hxt⟩).comp (flatLocalMotion hf x) := by
  obtain ⟨U, hU, hxU, hUs, ha⟩ := flatLocalMotion_spec hf x
  obtain ⟨V, hV, hxV, hVt, hb⟩ := flatLocalMotion_spec hg ⟨f x.1, hxt⟩
  apply flatLocalMotion_eq_of_local _ _ _ (hU.inter (hV.preimage (flatLocalMotion hf x).isometry.continuous))
  · exact ⟨hxU, by simpa [← ha hxU] using hxV⟩
  · intro y hy
    change g (f y) = _
    rw [ha hy.1, hb hy.2, OrientedRigidMotion.comp_apply]

theorem flatLocalMotion_inverse {e : OpenPartialHomeomorph Plane Plane}
    (he : LocallyOrientedRigid e e.source) (x : e.source) :
    flatLocalMotion he.inverse ⟨e x.1, e.map_source x.2⟩ =
      (flatLocalMotion he x).symm := by
  obtain ⟨U, hU, hxU, hUs, ha⟩ := flatLocalMotion_spec he x
  apply flatLocalMotion_eq_of_local _ _ _ (e.isOpen_image_of_subset_source hU hUs)
  · exact ⟨x, hxU, rfl⟩
  · rintro z ⟨y, hy, rfl⟩
    rw [e.left_inv (hUs hy), ha hy, OrientedRigidMotion.symm_apply_apply]

/-- A point in the common chart source really determines a source point of the transition. -/
theorem flatChartTransition_mem_source {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (ei ej : OpenPartialHomeomorph M Plane) (p : M)
    (hpi : p ∈ ei.source) (hpj : p ∈ ej.source) :
    ei p ∈ (ei.symm.trans ej).source := by
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨ei.map_source hpi, by simpa [ei.left_inv hpi] using hpj⟩

/-- The parameters are selected from an actual local representation of the chart transition. -/
noncomputable def flatChartMotion {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (h : OrientedFlatAtlas M) {ei ej : OpenPartialHomeomorph M Plane}
    (hei : ei ∈ atlas Plane M) (hej : ej ∈ atlas Plane M)
    (p : M) (hpi : p ∈ ei.source) (hpj : p ∈ ej.source) : OrientedRigidMotion :=
  flatLocalMotion (orientedFlatAtlas_transition_locallyRigid h hei hej)
    ⟨ei p, flatChartTransition_mem_source ei ej p hpi hpj⟩

theorem flatChartMotion_spec {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (h : OrientedFlatAtlas M) {ei ej : OpenPartialHomeomorph M Plane}
    (hei : ei ∈ atlas Plane M) (hej : ej ∈ atlas Plane M)
    (p : M) (hpi : p ∈ ei.source) (hpj : p ∈ ej.source) :
    ∃ U : Set Plane, IsOpen U ∧ ei p ∈ U ∧ U ⊆ (ei.symm.trans ej).source ∧
      Set.EqOn (ei.symm.trans ej) (flatChartMotion h hei hej p hpi hpj).apply U :=
  flatLocalMotion_spec (orientedFlatAtlas_transition_locallyRigid h hei hej)
    ⟨ei p, flatChartTransition_mem_source ei ej p hpi hpj⟩

theorem flatChartMotion_apply {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (h : OrientedFlatAtlas M) {ei ej : OpenPartialHomeomorph M Plane}
    (hei : ei ∈ atlas Plane M) (hej : ej ∈ atlas Plane M)
    (p : M) (hpi : p ∈ ei.source) (hpj : p ∈ ej.source) :
    (flatChartMotion h hei hej p hpi hpj).apply (ei p) = ej p := by
  obtain ⟨U, hU, hpU, hUs, ha⟩ := flatChartMotion_spec h hei hej p hpi hpj
  simpa [OpenPartialHomeomorph.trans_apply, ei.left_inv hpi] using (ha hpU).symm

theorem flatChartMotion_isLocallyConstant {M : Type*} [TopologicalSpace M]
    [ChartedSpace Plane M] (h : OrientedFlatAtlas M)
    {ei ej : OpenPartialHomeomorph M Plane}
    (hei : ei ∈ atlas Plane M) (hej : ej ∈ atlas Plane M) :
    IsLocallyConstant (fun p : ↥(ei.source ∩ ej.source) =>
      flatChartMotion h hei hej p.1 p.2.1 p.2.2) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  obtain ⟨U, hU, hpU, hUs, ha⟩ := flatChartMotion_spec h hei hej p p.2.1 p.2.2
  refine ⟨Subtype.val ⁻¹' (ei.source ∩ ei ⁻¹' U),
    (ei.isOpen_inter_preimage hU).preimage continuous_subtype_val, ⟨p.2.1, hpU⟩, ?_⟩
  intro q hq
  exact flatLocalMotion_eq_of_local _ _ _ hU hq.2 ha

theorem flatChartAngle_isLocallyConstant {M : Type*} [TopologicalSpace M]
    [ChartedSpace Plane M] (h : OrientedFlatAtlas M)
    {ei ej : OpenPartialHomeomorph M Plane}
    (hei : ei ∈ atlas Plane M) (hej : ej ∈ atlas Plane M) :
    IsLocallyConstant (fun p : ↥(ei.source ∩ ej.source) =>
      (flatChartMotion h hei hej p.1 p.2.1 p.2.2).angle) :=
  (flatChartMotion_isLocallyConstant h hei hej).comp OrientedRigidMotion.angle

/-- The partial coordinate transitions compose on their genuine common source;
    the direct transition is also defined there. -/
theorem flatChartTransition_comp_on_common {M : Type*} [TopologicalSpace M]
    (ei ej ek : OpenPartialHomeomorph M Plane) {z : Plane}
    (hij : z ∈ (ei.symm.trans ej).source)
    (hjk : (ei.symm.trans ej) z ∈ (ej.symm.trans ek).source) :
    z ∈ (ei.symm.trans ek).source ∧
      (ei.symm.trans ek) z = (ej.symm.trans ek) ((ei.symm.trans ej) z) := by
  have hi : z ∈ ei.symm.source := by
    rw [OpenPartialHomeomorph.trans_source] at hij
    exact hij.1
  have hj : ei.symm z ∈ ej.source := by
    rw [OpenPartialHomeomorph.trans_source] at hij
    exact hij.2
  have hk : ei.symm z ∈ ek.source := by
    rw [OpenPartialHomeomorph.trans_source] at hjk
    have h := hjk.2
    change ej.symm (ej (ei.symm z)) ∈ ek.source at h
    simpa [ej.left_inv hj] using h
  constructor
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hi, hk⟩
  · change ek (ei.symm z) = ek (ej.symm (ej (ei.symm z)))
    rw [ej.left_inv hj]

theorem flatChartMotion_cocycle {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (h : OrientedFlatAtlas M) {ei ej ek : OpenPartialHomeomorph M Plane}
    (hei : ei ∈ atlas Plane M) (hej : ej ∈ atlas Plane M) (hek : ek ∈ atlas Plane M)
    (p : M) (hpi : p ∈ ei.source) (hpj : p ∈ ej.source) (hpk : p ∈ ek.source) :
    flatChartMotion h hei hek p hpi hpk =
      (flatChartMotion h hej hek p hpj hpk).comp (flatChartMotion h hei hej p hpi hpj) := by
  obtain ⟨U, hU, hpU, hUs, ha⟩ := flatChartMotion_spec h hei hej p hpi hpj
  obtain ⟨V, hV, hpV, hVs, hb⟩ := flatChartMotion_spec h hej hek p hpj hpk
  apply flatLocalMotion_eq_of_local _ _ _
    (hU.inter (hV.preimage (flatChartMotion h hei hej p hpi hpj).isometry.continuous))
  · refine ⟨hpU, ?_⟩
    simpa [flatChartMotion_apply h hei hej p hpi hpj] using hpV
  · intro z hz
    have hjk : (ei.symm.trans ej) z ∈ (ej.symm.trans ek).source := by
      rw [ha hz.1]
      exact hVs hz.2
    have hcomp := flatChartTransition_comp_on_common ei ej ek (hUs hz.1) hjk
    calc
      (ei.symm.trans ek) z = (ej.symm.trans ek) ((ei.symm.trans ej) z) := hcomp.2
      _ = (flatChartMotion h hej hek p hpj hpk).apply
            ((flatChartMotion h hei hej p hpi hpj).apply z) := by
        rw [ha hz.1, hb hz.2]
      _ = ((flatChartMotion h hej hek p hpj hpk).comp
            (flatChartMotion h hei hej p hpi hpj)).apply z := by
        rw [OrientedRigidMotion.comp_apply]

theorem flatChartMotion_inverse {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (h : OrientedFlatAtlas M) {ei ej : OpenPartialHomeomorph M Plane}
    (hei : ei ∈ atlas Plane M) (hej : ej ∈ atlas Plane M)
    (p : M) (hpi : p ∈ ei.source) (hpj : p ∈ ej.source) :
    flatChartMotion h hej hei p hpj hpi = (flatChartMotion h hei hej p hpi hpj).symm := by
  have hv := flatLocalMotion_inverse (orientedFlatAtlas_transition_locallyRigid h hei hej)
    ⟨ei p, flatChartTransition_mem_source ei ej p hpi hpj⟩
  simpa [flatChartMotion, OpenPartialHomeomorph.trans_apply, ei.left_inv hpi] using hv

section ChartParameterLaws
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable (h : OrientedFlatAtlas M) {ei ej ek : OpenPartialHomeomorph M Plane}
variable (hei : ei ∈ atlas Plane M) (hej : ej ∈ atlas Plane M) (hek : ek ∈ atlas Plane M)
variable (p : M) (hpi : p ∈ ei.source) (hpj : p ∈ ej.source) (hpk : p ∈ ek.source)

theorem flatChartAngle_cocycle :
    (flatChartMotion h hei hek p hpi hpk).angle =
      (flatChartMotion h hej hek p hpj hpk).angle +
        (flatChartMotion h hei hej p hpi hpj).angle := by
  have h' := congrArg OrientedRigidMotion.angle (flatChartMotion_cocycle h hei hej hek p hpi hpj hpk)
  simpa [OrientedRigidMotion.comp] using h'

theorem flatChartRotation_cocycle :
    (flatChartMotion h hei hek p hpi hpk).rotation =
      (flatChartMotion h hej hek p hpj hpk).rotation *
        (flatChartMotion h hei hej p hpi hpj).rotation := by
  have h' := congrArg OrientedRigidMotion.rotation (flatChartMotion_cocycle h hei hej hek p hpi hpj hpk)
  simpa [OrientedRigidMotion.comp, OrientedRigidMotion.rotation] using h'

theorem flatChartTranslation_cocycle :
    (flatChartMotion h hei hek p hpi hpk).translation =
      ((flatChartMotion h hej hek p hpj hpk).rotation : ℂ) *
        (flatChartMotion h hei hej p hpi hpj).translation +
          (flatChartMotion h hej hek p hpj hpk).translation := by
  exact congrArg OrientedRigidMotion.translation (flatChartMotion_cocycle h hei hej hek p hpi hpj hpk)

omit hek hpk in
theorem flatChartAngle_inverse :
    (flatChartMotion h hej hei p hpj hpi).angle =
      -(flatChartMotion h hei hej p hpi hpj).angle := by
  exact congrArg OrientedRigidMotion.angle (flatChartMotion_inverse h hei hej p hpi hpj)

omit hek hpk in
theorem flatChartRotation_inverse :
    (flatChartMotion h hej hei p hpj hpi).rotation =
      (flatChartMotion h hei hej p hpi hpj).rotation⁻¹ := by
  have h' := congrArg OrientedRigidMotion.rotation (flatChartMotion_inverse h hei hej p hpi hpj)
  simpa [OrientedRigidMotion.symm, OrientedRigidMotion.rotation] using h'

omit hek hpk in
theorem flatChartTranslation_inverse :
    (flatChartMotion h hej hei p hpj hpi).translation =
      -(((flatChartMotion h hei hej p hpi hpj).rotation⁻¹ : Circle) : ℂ) *
        (flatChartMotion h hei hej p hpi hpj).translation := by
  have h' := congrArg OrientedRigidMotion.translation (flatChartMotion_inverse h hei hej p hpi hpj)
  simpa [OrientedRigidMotion.symm, OrientedRigidMotion.rotation] using h'
end ChartParameterLaws

#print axioms Q32Legacy.flatLocalMotion
#print axioms Q32Legacy.flatLocalMotion_spec
#print axioms Q32Legacy.flatLocalMotion_eq_of_local
#print axioms Q32Legacy.flatLocalAngle_isLocallyConstant
#print axioms Q32Legacy.flatChartMotion
#print axioms Q32Legacy.flatChartMotion_spec
#print axioms Q32Legacy.flatChartAngle_cocycle
#print axioms Q32Legacy.flatChartRotation_cocycle
#print axioms Q32Legacy.flatChartTranslation_cocycle
#print axioms Q32Legacy.flatChartAngle_inverse
#print axioms Q32Legacy.flatChartRotation_inverse
#print axioms Q32Legacy.flatChartTranslation_inverse
#print axioms Q32Legacy.flatChartTransition_mem_source
#print axioms Q32Legacy.flatChartTransition_comp_on_common
#print axioms Q32Legacy.flatChartMotion_apply
#print axioms Q32Legacy.flatChartMotion_isLocallyConstant
#print axioms Q32Legacy.flatChartAngle_isLocallyConstant
#print axioms Q32Legacy.flatChartMotion_cocycle
#print axioms Q32Legacy.flatChartMotion_inverse
#print axioms Q32Legacy.OrientedRigidMotion.eq_of_eqOn_nonempty_open
#print axioms Q32Legacy.flatLocalMotion_isLocallyConstant
#print axioms Q32Legacy.flatLocalMotion_comp
#print axioms Q32Legacy.flatLocalMotion_inverse

end Q32Legacy
