import Q32CompatibleDiskGerms

noncomputable section
open Set
namespace Q32.FlatSurface.FourierParallel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

/-- A compatible chart outside the chosen atlas uses local transitions into
the original atlas. This does not change the charted-space typeclass. -/
def AuxFlatChart (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M] :=
  {c : OpenPartialHomeomorph M Plane // ∀ e : DirectionChart M,
    LocallyOrientedRigid (c.symm.trans e.val) (c.symm.trans e.val).source}

noncomputable def auxDiskMotion (c : AuxFlatChart M) (e : DirectionChart M)
    (p : M) (hpc : p ∈ c.val.source) (hpe : p ∈ e.val.source) : OrientedRigidMotion :=
  flatLocalMotion (c.property e) ⟨c.val p, flatChartTransition_mem_source c.val e.val p hpc hpe⟩

theorem auxDiskMotion_spec (c : AuxFlatChart M) (e : DirectionChart M)
    (p : M) (hpc : p ∈ c.val.source) (hpe : p ∈ e.val.source) :
    ∃ U : Set Plane, IsOpen U ∧ c.val p ∈ U ∧ U ⊆ (c.val.symm.trans e.val).source ∧
      EqOn (c.val.symm.trans e.val) (auxDiskMotion c e p hpc hpe).apply U :=
  flatLocalMotion_spec (c.property e) ⟨c.val p, flatChartTransition_mem_source c.val e.val p hpc hpe⟩

theorem auxDiskMotion_apply (c : AuxFlatChart M) (e : DirectionChart M)
    (p : M) (hpc : p ∈ c.val.source) (hpe : p ∈ e.val.source) :
    (auxDiskMotion c e p hpc hpe).apply (c.val p) = e.val p := by
  obtain ⟨U,hU,hpU,hUs,ha⟩ := auxDiskMotion_spec c e p hpc hpe
  simpa only [OpenPartialHomeomorph.trans_apply, c.val.left_inv hpc] using (ha hpU).symm

theorem auxDiskMotion_cocycle (h : OrientedFlatAtlas M)
    (c : AuxFlatChart M) (e f : DirectionChart M)
    (p : M) (hpc : p ∈ c.val.source) (hpe : p ∈ e.val.source) (hpf : p ∈ f.val.source) :
    auxDiskMotion c f p hpc hpf =
      (flatChartMotion h e.property f.property p hpe hpf).comp (auxDiskMotion c e p hpc hpe) := by
  obtain ⟨U,hU,hpU,hUs,ha⟩ := auxDiskMotion_spec c e p hpc hpe
  obtain ⟨V,hV,hpV,hVs,hb⟩ := flatChartMotion_spec h e.property f.property p hpe hpf
  apply flatLocalMotion_eq_of_local _ _ _
    (hU.inter (hV.preimage (auxDiskMotion c e p hpc hpe).isometry.continuous))
  · refine ⟨hpU, ?_⟩
    change (auxDiskMotion c e p hpc hpe).apply (c.val p) ∈ V
    rwa [auxDiskMotion_apply c e p hpc hpe]
  · intro z hz
    have hnext : (c.val.symm.trans e.val) z ∈ (e.val.symm.trans f.val).source := by
      rw [ha hz.1]
      exact hVs hz.2
    have hh := flatChartTransition_comp_on_common c.val e.val f.val (hUs hz.1) hnext
    calc
      (c.val.symm.trans f.val) z = (e.val.symm.trans f.val) ((c.val.symm.trans e.val) z) := hh.2
      _ = (flatChartMotion h e.property f.property p hpe hpf).apply
          ((auxDiskMotion c e p hpc hpe).apply z) := by rw [ha hz.1, hb hz.2]
      _ = _ := (OrientedRigidMotion.comp_apply _ _ _).symm

/-- The frame from an auxiliary chart gives the same direction quotient
element whether read through any old chart containing the point. -/
theorem directionMk_aux_chart_independent (h : OrientedFlatAtlas M)
    (c : AuxFlatChart M) (e f : DirectionChart M)
    (p : M) (hpc : p ∈ c.val.source) (hpe : p ∈ e.val.source) (hpf : p ∈ f.val.source)
    (θ : Real.Angle) :
    directionMk h e p hpe (θ + (auxDiskMotion c e p hpc hpe).angle) =
      directionMk h f p hpf (θ + (auxDiskMotion c f p hpc hpf).angle) := by
  apply (directionMk_eq_iff h e f p p hpe hpf _ _).mpr
  refine ⟨rfl, ?_⟩
  change θ + (auxDiskMotion c f p hpc hpf).angle =
    (θ + (auxDiskMotion c e p hpc hpe).angle) +
      (flatChartMotion h e.property f.property p hpe hpf).angle
  rw [auxDiskMotion_cocycle h c e f p hpc hpe hpf]
  simp only [OrientedRigidMotion.comp]
  abel

def auxDirectionMk (h : OrientedFlatAtlas M) (c : AuxFlatChart M)
    (x : c.val.source) (θ : Real.Angle) : DirectionBundle h :=
  let e : DirectionChart M := ⟨chartAt Plane x.val, chart_mem_atlas _ _⟩
  let he : x.val ∈ e.val.source := mem_chart_source _ _
  directionMk h e x.val he (θ + (auxDiskMotion c e x.val x.property he).angle)

theorem auxDirectionMk_eq_old (h : OrientedFlatAtlas M) (c : AuxFlatChart M)
    (x : c.val.source) (θ : Real.Angle) (e : DirectionChart M) (he : x.val ∈ e.val.source) :
    auxDirectionMk h c x θ =
      directionMk h e x.val he (θ + (auxDiskMotion c e x.val x.property he).angle) :=
  directionMk_aux_chart_independent h c _ _ x.val x.property _ he θ

@[simp] theorem auxDirectionMk_proj (h : OrientedFlatAtlas M) (c : AuxFlatChart M)
    (x : c.val.source) (θ : Real.Angle) :
    directionProj h (auxDirectionMk h c x θ) = x.val := rfl

def auxDirectionMap (h : OrientedFlatAtlas M) (c : AuxFlatChart M)
    (x : c.val.source × Real.Angle) :
    {q : DirectionBundle h // directionProj h q ∈ c.val.source} :=
  ⟨auxDirectionMk h c x.1 x.2, by simpa using x.1.property⟩

theorem auxDirectionMap_bijective (h : OrientedFlatAtlas M) (c : AuxFlatChart M) :
    Function.Bijective (auxDirectionMap h c) := by
  constructor
  · rintro ⟨x,θ⟩ ⟨y,η⟩ hh
    have hxy : x = y := by
      apply Subtype.ext
      have hp := congrArg (fun q : {q : DirectionBundle h // directionProj h q ∈ c.val.source} =>
        directionProj h q.val) hh
      exact hp
    subst y
    let e : DirectionChart M := ⟨chartAt Plane x.val, chart_mem_atlas _ _⟩
    have he : x.val ∈ e.val.source := mem_chart_source _ _
    have hEq : auxDirectionMk h c x θ = auxDirectionMk h c x η := congrArg Subtype.val hh
    rw [auxDirectionMk_eq_old h c x θ e he, auxDirectionMk_eq_old h c x η e he] at hEq
    let A := auxDiskMotion c e x.val x.property he
    have hEq' : directionLocalMk h e (⟨x.val,he⟩,θ + A.angle) =
        directionLocalMk h e (⟨x.val,he⟩,η + A.angle) := Subtype.ext hEq
    have hθ := congrArg Prod.snd (directionLocalMk_injective h e hEq')
    exact Prod.ext rfl (add_right_cancel hθ)
  · intro y
    let p := directionProj h y.val
    let e : DirectionChart M := ⟨chartAt Plane p, chart_mem_atlas _ _⟩
    have he : p ∈ e.val.source := mem_chart_source _ _
    let y' : {q : DirectionBundle h // directionProj h q ∈ e.val.source} := ⟨y.val,he⟩
    let w := directionLocalEquiv h e y'
    have hw : w.1.val = p := directionLocalEquiv_base h e y'
    let x : c.val.source := ⟨w.1.val, hw.symm ▸ y.property⟩
    let θ := w.2 - (auxDiskMotion c e x.val x.property w.1.property).angle
    refine ⟨(x,θ), Subtype.ext ?_⟩
    change auxDirectionMk h c x θ = y.val
    rw [auxDirectionMk_eq_old h c x θ e w.1.property]
    dsimp only [θ]
    rw [sub_add_cancel]
    exact congrArg Subtype.val ((directionLocalEquiv h e).symm_apply_apply y')

/-- Coordinates for the genuine direction bundle on an auxiliary chart. -/
def auxDirectionEquiv (h : OrientedFlatAtlas M) (c : AuxFlatChart M) :
    {q : DirectionBundle h // directionProj h q ∈ c.val.source} ≃
      (c.val.source × Real.Angle) :=
  (Equiv.ofBijective (auxDirectionMap h c) (auxDirectionMap_bijective h c)).symm

theorem auxDirectionEquiv_mk (h : OrientedFlatAtlas M) (c : AuxFlatChart M)
    (x : c.val.source) (θ : Real.Angle) :
    auxDirectionEquiv h c (auxDirectionMap h c (x,θ)) = (x,θ) :=
  (auxDirectionEquiv h c).apply_symm_apply _

theorem auxDirectionEquiv_base (h : OrientedFlatAtlas M) (c : AuxFlatChart M)
    (q : {q : DirectionBundle h // directionProj h q ∈ c.val.source}) :
    (auxDirectionEquiv h c q).1.val = directionProj h q.val := by
  have heq := congrArg (fun z => directionProj h z.val) ((auxDirectionEquiv h c).symm_apply_apply q)
  exact heq

#print axioms auxDirectionMap_bijective
#print axioms auxDirectionEquiv_base
#print axioms auxDiskMotion_cocycle
#print axioms directionMk_aux_chart_independent
#print axioms auxDirectionMk_eq_old
end Q32.FlatSurface.FourierParallel
