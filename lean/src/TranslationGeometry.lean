import BilliardBridge

/-! Actual translations of whole mirrors, physical phase states and counting
configurations. No transformation of the labelled Raw probability space is
asserted. The geometric matching retains every mirror index and multiplicity. -/
noncomputable section
open Set MeasureTheory
open scoped NNReal Classical

namespace Q32.TranslationGeometry

def planeTranslation (a : Plane) : Plane ≃ᵢ Plane := IsometryEquiv.addRight a

@[simp] theorem planeTranslation_apply (a x : Plane) :
    planeTranslation a x = x + a := rfl

def markedTranslation (a : Plane) (p : PoissonModel.Marked) : PoissonModel.Marked :=
  (p.1 + a, p.2)

theorem measurable_markedTranslation (a : Plane) : Measurable (markedTranslation a) :=
  (measurable_fst.add measurable_const).prodMk measurable_snd

def configurationTranslation (a : Plane) (η : Measure PoissonModel.Marked) :
    Measure PoissonModel.Marked := Measure.map (markedTranslation a) η

theorem measurable_configurationTranslation (a : Plane) :
    Measurable (configurationTranslation a) :=
  Measure.measurable_map _ (measurable_markedTranslation a)

@[simp] theorem configurationTranslation_neg_apply (a : Plane)
    (η : Measure PoissonModel.Marked) :
    configurationTranslation (-a) (configurationTranslation a η) = η := by
  unfold configurationTranslation
  rw [Measure.map_map (measurable_markedTranslation (-a)) (measurable_markedTranslation a)]
  have hid : markedTranslation (-a) ∘ markedTranslation a = id := by
    funext p
    cases p
    simp [markedTranslation, add_assoc]
  rw [hid, Measure.map_id]

def translateSegment (a : Plane) (s : Segment) : Segment where
  center := s.center + a
  inclination := s.inclination
  length := s.length
  length_pos := s.length_pos

structure MirrorTranslation (E F : MirrorEnvironment) (a : Plane) where
  indexEquiv : E.Index ≃ F.Index
  mirror_eq : ∀ i, F.mirror (indexEquiv i) = translateSegment a (E.mirror i)

def translatePhase (a : Plane) (z : Phase) : Phase := (z.1 + a, z.2)

@[simp] theorem translatePhase_neg_apply (a : Plane) (z : Phase) :
    translatePhase (-a) (translatePhase a z) = z := by
  cases z
  simp [translatePhase, add_assoc]

theorem carrier_translateSegment (a : Plane) (s : Segment) :
    (translateSegment a s).carrier = planeTranslation a '' s.carrier := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective s.inclination
  have hmark : (θ : Inclination) = (translateSegment a s).inclination := hθ
  rw [(translateSegment a s).carrier_of_angle θ hmark, s.carrier_of_angle θ hθ]
  have h := image_segment ℝ (AffineEquiv.vaddConst ℝ a).toAffineMap
    (endpointMinusAt s.center s.length θ) (endpointPlusAt s.center s.length θ)
  simpa [carrierAt, translateSegment, endpointMinusAt, endpointPlusAt,
    planeTranslation, add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using h.symm

theorem relativeInterior_translateSegment (a : Plane) (s : Segment) :
    (translateSegment a s).relativeInterior = planeTranslation a '' s.relativeInterior := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective s.inclination
  have hmark : (θ : Inclination) = (translateSegment a s).inclination := hθ
  rw [(translateSegment a s).relativeInterior_of_angle θ hmark,
    s.relativeInterior_of_angle θ hθ]
  have h := image_openSegment ℝ (AffineEquiv.vaddConst ℝ a).toAffineMap
    (endpointMinusAt s.center s.length θ) (endpointPlusAt s.center s.length θ)
  simpa [interiorAt, translateSegment, endpointMinusAt, endpointPlusAt,
    planeTranslation, add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using h.symm

@[simp] theorem translateSegment_neg_apply (a : Plane) (s : Segment) :
    translateSegment (-a) (translateSegment a s) = s := by
  cases s
  simp [translateSegment, add_assoc]

def MirrorTranslation.symm {E F : MirrorEnvironment} {a : Plane}
    (h : MirrorTranslation E F a) : MirrorTranslation F E (-a) where
  indexEquiv := h.indexEquiv.symm
  mirror_eq := by
    intro j
    have hj := h.mirror_eq (h.indexEquiv.symm j)
    simp only [Equiv.apply_symm_apply] at hj
    rw [hj, translateSegment_neg_apply]

theorem ray_translate (a : Plane) (z : Phase) (t : ℝ) :
    Billiard.ray (translatePhase a z) t = planeTranslation a (Billiard.ray z t) := by
  simp [Billiard.ray, translatePhase, add_assoc, add_comm]

theorem MirrorTranslation.mirrors (E F : MirrorEnvironment) (a : Plane)
    (h : MirrorTranslation E F a) : F.mirrors = planeTranslation a '' E.mirrors := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨i, rfl⟩ := h.indexEquiv.surjective j
    rw [h.mirror_eq i, carrier_translateSegment] at hj
    obtain ⟨y, hy, rfl⟩ := hj
    exact ⟨y, Set.mem_iUnion.mpr ⟨i, hy⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    apply Set.mem_iUnion.mpr
    refine ⟨h.indexEquiv i, ?_⟩
    rw [h.mirror_eq i, carrier_translateSegment]
    exact Set.mem_image_of_mem _ hi

theorem MirrorTranslation.vacant (E F : MirrorEnvironment) (a : Plane)
    (h : MirrorTranslation E F a) (x : Plane) :
    x + a ∈ F.vacant ↔ x ∈ E.vacant := by
  change planeTranslation a x ∉ F.mirrors ↔ x ∉ E.mirrors
  rw [h.mirrors E F a]
  exact not_congr (planeTranslation a).injective.mem_set_image

theorem MirrorTranslation.vacant_set (E F : MirrorEnvironment) (a : Plane)
    (h : MirrorTranslation E F a) : F.vacant = planeTranslation a '' E.vacant := by
  ext y
  obtain ⟨x, rfl⟩ := (planeTranslation a).surjective y
  exact (h.vacant E F a x).trans (planeTranslation a).injective.mem_set_image.symm

theorem MirrorTranslation.component (E F : MirrorEnvironment) (a : Plane)
    (h : MirrorTranslation E F a) (x : Plane) :
    vacantComponent F (x + a) = planeTranslation a '' vacantComponent E x := by
  by_cases hx : x ∈ E.vacant
  · rw [vacantComponent, vacantComponent, h.vacant_set E F a]
    exact ((planeTranslation a).toHomeomorph.image_connectedComponentIn hx).symm
  · rw [vacantComponent_eq_empty hx,
      vacantComponent_eq_empty (mt (h.vacant E F a x).mp hx), Set.image_empty]

theorem freeFrom_translate (E F : MirrorEnvironment) (a : Plane)
    (h : MirrorTranslation E F a) (z : Phase) :
    Billiard.FreeFrom F (translatePhase a z) ↔ Billiard.FreeFrom E z := by
  unfold Billiard.FreeFrom
  simp only [ray_translate, h.mirrors E F a, (planeTranslation a).injective.mem_set_image]

theorem flightStep_translate (E F : MirrorEnvironment) (a : Plane)
    (h : MirrorTranslation E F a) (p q : Phase) (τ : ℝ) (i : E.Index)
    (hi : Billiard.FlightStep E p q τ i) :
    Billiard.FlightStep F (translatePhase a p) (translatePhase a q) τ (h.indexEquiv i) := by
  obtain ⟨hfirst, hord, rfl⟩ := hi
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Billiard.FirstContact, ray_translate, h.mirrors E F a,
      (planeTranslation a).injective.mem_set_image] using hfirst
  · obtain ⟨hinterior, hunique, hnon⟩ := hord
    refine ⟨?_, ?_, ?_⟩
    · rw [ray_translate, h.mirror_eq i, relativeInterior_translateSegment]
      exact Set.mem_image_of_mem _ hinterior
    · intro j hj
      obtain ⟨k, rfl⟩ := h.indexEquiv.surjective j
      have hki : k ≠ i := fun heq => hj (congrArg h.indexEquiv heq)
      rw [ray_translate, h.mirror_eq k, carrier_translateSegment,
        (planeTranslation a).injective.mem_set_image]
      exact hunique k hki
    · simpa only [translatePhase, h.mirror_eq i, translateSegment] using hnon
  · rw [ray_translate]
    simp only [translatePhase, h.mirror_eq i, translateSegment, planeTranslation_apply]

/-- Translate the actual physical finite/free or infinite/full-clock witness. -/
theorem globalTrace_translate (E F : MirrorEnvironment) (a : Plane)
    (h : MirrorTranslation E F a) (z : Phase) (X : ℝ≥0 → Plane)
    (hX : Billiard.GlobalTrace E z X) :
    Billiard.GlobalTrace F (translatePhase a z) (fun t => planeTranslation a (X t)) := by
  obtain ⟨hv, q, T, hq, hT, hlegs⟩ := hX
  refine ⟨(h.vacant E F a z.1).mpr hv, (fun n => translatePhase a (q n)), T,
    congrArg (translatePhase a) hq, hT, ?_⟩
  rcases hlegs with hfinite | hinfinite
  · obtain ⟨N, hstep, hfree, hsegment, htail⟩ := hfinite
    left
    refine ⟨N, ?_, (freeFrom_translate E F a h _).mpr hfree, ?_, ?_⟩
    · intro n hn
      obtain ⟨i, hi⟩ := hstep n hn
      exact ⟨h.indexEquiv i, flightStep_translate E F a h _ _ _ i hi⟩
    · intro n hn t ht ht'
      change planeTranslation a (X t) =
        Billiard.ray (translatePhase a (q n)) ((t : ℝ) - (T n : ℝ))
      rw [hsegment n hn t ht ht', ray_translate]
    · intro t ht
      change planeTranslation a (X t) =
        Billiard.ray (translatePhase a (q N)) ((t : ℝ) - (T N : ℝ))
      rw [htail t ht, ray_translate]
  · obtain ⟨hstep, hcover, hsegment⟩ := hinfinite
    right
    refine ⟨?_, hcover, ?_⟩
    · intro n
      obtain ⟨i, hi⟩ := hstep n
      exact ⟨h.indexEquiv i, flightStep_translate E F a h _ _ _ i hi⟩
    · intro n t ht ht'
      change planeTranslation a (X t) =
        Billiard.ray (translatePhase a (q n)) ((t : ℝ) - (T n : ℝ))
      rw [hsegment n t ht ht', ray_translate]

/-- A real slot transport gives the actual translated mirror family. -/
def mirrorTranslation_of_slot_transport (ε : ℝ) (hε : 0 < ε)
    (ω ω' : PoissonModel.Raw) (a : Plane)
    (e : PoissonModel.ActiveSlot ω ≃ PoissonModel.ActiveSlot ω')
    (hp : ∀ s, PoissonModel.point ω' (e s).val = PoissonModel.point ω s.val + a)
    (hm : ∀ s, PoissonModel.mark ω' (e s).val = PoissonModel.mark ω s.val) :
    MirrorTranslation (RandomBilliard.environment ε hε ω)
      (RandomBilliard.environment ε hε ω') a where
  indexEquiv := e
  mirror_eq := by
    intro s
    change PoissonModel.segment ε hε ω' (e s) =
      translateSegment a (PoissonModel.segment ε hε ω s)
    simp only [PoissonModel.segment, translateSegment, hp s, hm s]

/-- The actual topological component event translates, also at mirror points. -/
theorem unbounded_translate (E F : MirrorEnvironment) (a : Plane)
    (h : MirrorTranslation E F a) (x : Plane) :
    InUnboundedComponent F (x + a) ↔ InUnboundedComponent E x := by
  unfold InUnboundedComponent
  rw [h.vacant E F a, h.component E F a]
  apply and_congr_right
  intro _
  apply not_congr
  rw [Metric.isBounded_image_iff, Metric.isBounded_iff]
  simp only [(planeTranslation a).isometry.dist_eq]

/-- Forward covariance transfers physical translated traces to the fixed
operational position through the independent realization/uniqueness bridge. -/
theorem trueEscape_translate (E F : MirrorEnvironment) (a : Plane)
    (h : MirrorTranslation E F a) (z : Phase) (hz : Billiard.TrueEscape E z) :
    Billiard.TrueEscape F (translatePhase a z) := by
  have hphysical := Billiard.position_realizes_globalTrace E z hz.1
  have htranslated := globalTrace_translate E F a h z
    (fun t : ℝ≥0 => Billiard.position E z (t : ℝ)) hphysical
  have hregular := (Billiard.regular_iff_globalTrace F (translatePhase a z)).mpr
    ⟨_, htranslated⟩
  have hactual := Billiard.position_realizes_globalTrace F (translatePhase a z) hregular
  have heq := Billiard.globalTrace_unique F (translatePhase a z)
    (fun t : ℝ≥0 => planeTranslation a (Billiard.position E z (t : ℝ)))
    (fun t : ℝ≥0 => Billiard.position F (translatePhase a z) (t : ℝ))
    htranslated hactual
  refine ⟨hregular, ?_⟩
  intro n
  obtain ⟨m, hm⟩ := exists_nat_gt ((n : ℝ) + ‖a‖)
  obtain ⟨t, ht, hmt⟩ := hz.2 m
  refine ⟨t, ht, ?_⟩
  have hpoint := congrFun heq ⟨t, ht⟩
  change planeTranslation a (Billiard.position E z t) =
    Billiard.position F (translatePhase a z) t at hpoint
  rw [← hpoint, planeTranslation_apply]
  have htriangle : ‖Billiard.position E z t‖ ≤
      ‖Billiard.position E z t + a‖ + ‖a‖ := by
    calc
      _ = ‖(Billiard.position E z t + a) - a‖ := by simp
      _ ≤ _ := norm_sub_le _ _
  linarith

/-- True escape translates on all initial states, including regularity failure.
Unboundedness is invariant under a fixed translation; norms are not equal. -/
theorem trueEscape_translate_iff (E F : MirrorEnvironment) (a : Plane)
    (h : MirrorTranslation E F a) (z : Phase) :
    Billiard.TrueEscape F (translatePhase a z) ↔ Billiard.TrueEscape E z := by
  constructor
  · intro hz
    simpa only [translatePhase_neg_apply] using
      trueEscape_translate F E (-a) h.symm (translatePhase a z) hz
  · exact trueEscape_translate E F a h z

#print axioms configurationTranslation_neg_apply
#print axioms carrier_translateSegment
#print axioms relativeInterior_translateSegment
#print axioms flightStep_translate
#print axioms globalTrace_translate
#print axioms mirrorTranslation_of_slot_transport
#print axioms unbounded_translate
#print axioms trueEscape_translate
#print axioms trueEscape_translate_iff

end Q32.TranslationGeometry
