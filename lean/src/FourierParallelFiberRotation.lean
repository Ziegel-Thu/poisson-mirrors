import FourierParallelFlowContinuous
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open Set MeasureTheory
open scoped ENNReal Topology
namespace Q32.FlatSurface.FourierParallel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

/-- Add a fixed angle in every actual chart; angle addition commutes with
the true flat-atlas transition. -/
def fiberRotate (h : OrientedFlatAtlas M) (γ : Direction) : DirectionBundle h → DirectionBundle h :=
  Quotient.lift (fun u : DirectionRepresentative M =>
    directionMk h u.chart u.point u.mem_source (u.angle + γ)) (by
    intro u v huv
    rcases u with ⟨i,p,hi,a⟩
    rcases v with ⟨j,q,hj,b⟩
    rcases huv with ⟨hp,ha⟩
    cases hp
    apply (directionMk_eq_iff h i j p p hi hj (a+γ) (b+γ)).mpr
    refine ⟨rfl, ?_⟩
    dsimp at ha ⊢
    rw [ha]
    abel)

@[simp] theorem fiberRotate_mk (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (p : M) (hp : p ∈ e.val.source) (θ γ : Direction) :
    fiberRotate h γ (directionMk h e p hp θ) = directionMk h e p hp (θ + γ) := rfl

@[simp] theorem fiberRotate_proj (h : OrientedFlatAtlas M)
    (γ : Direction) (q : DirectionBundle h) :
    directionProj h (fiberRotate h γ q) = directionProj h q := by
  refine Quotient.inductionOn q ?_
  rintro ⟨e,p,hp,θ⟩
  rfl

@[simp] theorem fiberRotate_zero (h : OrientedFlatAtlas M) (q : DirectionBundle h) :
    fiberRotate h 0 q = q := by
  refine Quotient.inductionOn q ?_
  rintro ⟨e,p,hp,θ⟩
  change directionMk h e p hp (θ + 0) = directionMk h e p hp θ
  rw [add_zero]

theorem fiberRotate_add (h : OrientedFlatAtlas M) (γ β : Direction) (q : DirectionBundle h) :
    fiberRotate h (γ + β) q = fiberRotate h γ (fiberRotate h β q) := by
  refine Quotient.inductionOn q ?_
  rintro ⟨e,p,hp,θ⟩
  change directionMk h e p hp (θ + (γ + β)) = directionMk h e p hp (θ + β + γ)
  congr 1
  abel

theorem fiberRotate_jointContinuous (h : OrientedFlatAtlas M) :
    Continuous (fun z : Direction × DirectionBundle h => fiberRotate h z.1 z.2) := by
  let V (e : DirectionChart M) : Set (DirectionBundle h) :=
    {q | directionProj h q ∈ e.val.source}
  let W (e : DirectionChart M) : Set (Direction × DirectionBundle h) := Prod.snd ⁻¹' V e
  apply continuous_of_continuousOn_iUnion_of_isOpen (s := W)
  · intro e
    rw [continuousOn_iff_continuous_restrict]
    let coord (w : W e) : e.val.source × Direction :=
      directionLocalHomeomorph h e ⟨w.val.2, w.property⟩
    have hc : Continuous coord := (directionLocalHomeomorph h e).continuous.comp
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hc' : Continuous (fun w : W e => ((coord w).1, (coord w).2 + w.val.1)) :=
      hc.fst.prodMk (hc.snd.add (continuous_fst.comp continuous_subtype_val))
    refine ((directionChartMap_continuous h e).comp hc').congr ?_
    intro w
    have hrep : directionMk h e (coord w).1 (coord w).1.property (coord w).2 = w.val.2 :=
      congrArg Subtype.val ((directionLocalHomeomorph h e).symm_apply_apply
        ⟨w.val.2, w.property⟩)
    change directionMk h e (coord w).1 (coord w).1.property
      ((coord w).2 + w.val.1) = fiberRotate h w.val.1 w.val.2
    rw [← hrep, fiberRotate_mk]
  · intro e
    exact (isOpen_directionProj_source h e).preimage continuous_snd
  · apply Set.eq_univ_of_univ_subset
    intro q _
    let p := directionProj h q.2
    let e : DirectionChart M := ⟨chartAt Plane p, chart_mem_atlas Plane p⟩
    exact mem_iUnion.mpr ⟨e, mem_chart_source Plane p⟩

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

private theorem angleHaar_shift_preserving (γ : Direction) :
    MeasurePreserving (fun θ : Direction => θ + γ) angleHaar angleHaar := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  change MeasurePreserving (fun θ : AddCircle (2 * Real.pi) => θ + (show AddCircle (2 * Real.pi) from γ))
    AddCircle.haarAddCircle AddCircle.haarAddCircle
  exact measurePreserving_add_right _ _

theorem fiberRotate_measurePreserving (h : OrientedFlatAtlas M)
    (μ : FlatMeasures h) (γ : Direction) :
    MeasurePreserving (fiberRotate h γ) μ.liouville μ.liouville := by
  have hm : Measurable (fiberRotate h γ) := ((fiberRotate_jointContinuous h).comp
    (continuous_const.prodMk continuous_id)).measurable
  refine ⟨hm, ?_⟩
  obtain ⟨C, hC, _, hc⟩ := direction_countable_chart_cover h
  letI : Countable C := hC.to_subtype
  have hc' : (⋃ e : C, {q : DirectionBundle h | directionProj h q ∈ e.val.val.source}) = univ := by
    simpa only [iUnion_subtype] using hc
  apply Measure.ext_of_iUnion_eq_univ hc'
  intro e
  let V := {q : DirectionBundle h | directionProj h q ∈ e.val.val.source}
  have hV : MeasurableSet V := (isOpen_directionProj_source h e.val).measurableSet
  change (Measure.map (fiberRotate h γ) μ.liouville).restrict V = μ.liouville.restrict V
  rw [Measure.restrict_map hm hV]
  have hinv : fiberRotate h γ ⁻¹' V = V := by ext q; simp [V]
  rw [hinv]
  change Measure.map (fiberRotate h γ)
    (μ.liouville.restrict {q | directionProj h q ∈ e.val.val.source}) = _
  rw [μ.liouville_chart e.val]
  let ν := μ.area.comap (Subtype.val : e.val.val.source → M)
  let R : e.val.val.source × Direction → e.val.val.source × Direction :=
    fun q => (q.1, q.2 + γ)
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  letI : IsProbabilityMeasure angleHaar := by
    change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
    infer_instance
  have hshift := angleHaar_shift_preserving γ
  have hmshift : Measurable (Function.uncurry
      (fun _ : e.val.val.source => fun θ : Direction => θ + γ)) :=
    hshift.measurable.comp measurable_snd
  have hR : MeasurePreserving R (ν.prod angleHaar) (ν.prod angleHaar) :=
    by
      have hRm : Measurable R := measurable_fst.prodMk hmshift
      refine ⟨hRm, ?_⟩
      ext A hA
      rw [Measure.map_apply hRm hA, Measure.prod_apply (hRm hA), Measure.prod_apply hA]
      apply lintegral_congr
      intro p
      change angleHaar ((fun θ : Direction => θ + γ) ⁻¹'
          ((fun θ : Direction => (p,θ)) ⁻¹' A)) = _
      rw [← Measure.map_apply hshift.measurable (measurable_prodMk_left hA), hshift.map_eq]
  change Measure.map (fiberRotate h γ) (Measure.map (directionChartMap h e.val)
    (ν.prod angleHaar)) = Measure.map (directionChartMap h e.val) (ν.prod angleHaar)
  rw [Measure.map_map hm (directionChartMap_continuous h e.val).measurable]
  have hcompat : fiberRotate h γ ∘ directionChartMap h e.val =
      directionChartMap h e.val ∘ R := by ext ⟨p,θ⟩; rfl
  rw [hcompat, ← Measure.map_map (directionChartMap_continuous h e.val).measurable
    hR.measurable, hR.map_eq]

#print axioms fiberRotate_jointContinuous
#print axioms fiberRotate_measurePreserving
end Q32.FlatSurface.FourierParallel
