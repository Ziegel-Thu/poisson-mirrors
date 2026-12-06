import ParallelNormCocycle

/-! Local constant representatives are glued through their actual norms.
Agreement on each overlap is upgraded from AE to pointwise by positivity of
actual area on nonempty open patches. No uncountable AE intersection is used. -/

noncomputable section
open Set MeasureTheory

namespace Q32.FlatSurface.ParallelNormGlue

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

abbrev sourceMeasure (area : Measure M) (e : DirectionChart M) : Measure e.val.source :=
  area.comap (Subtype.val : e.val.source → M)

abbrev overlapMeasure (area : Measure M) (ei ej : DirectionChart M) :
    Measure ↥(ei.val.source ∩ ej.val.source) :=
  area.comap (Subtype.val : ↥(ei.val.source ∩ ej.val.source) → M)

def overlapLeft (ei ej : DirectionChart M) (p : ↥(ei.val.source ∩ ej.val.source)) :
    ei.val.source := ⟨p.val, p.property.1⟩

def overlapRight (ei ej : DirectionChart M) (p : ↥(ei.val.source ∩ ej.val.source)) :
    ej.val.source := ⟨p.val, p.property.2⟩

theorem overlapLeft_isOpenEmbedding (ei ej : DirectionChart M) :
    Topology.IsOpenEmbedding (overlapLeft ei ej) := by
  apply Topology.IsOpenEmbedding.of_comp (overlapLeft ei ej)
    ei.val.open_source.isOpenEmbedding_subtypeVal
  exact (ei.val.open_source.inter ej.val.open_source).isOpenEmbedding_subtypeVal

theorem overlapRight_isOpenEmbedding (ei ej : DirectionChart M) :
    Topology.IsOpenEmbedding (overlapRight ei ej) := by
  apply Topology.IsOpenEmbedding.of_comp (overlapRight ei ej)
    ej.val.open_source.isOpenEmbedding_subtypeVal
  exact (ei.val.open_source.inter ej.val.open_source).isOpenEmbedding_subtypeVal

theorem overlapMeasure_eq_comap_left (area : Measure M) (ei ej : DirectionChart M) :
    overlapMeasure area ei ej = (sourceMeasure area ei).comap (overlapLeft ei ej) := by
  symm
  exact Measure.comap_comap
    (overlapLeft_isOpenEmbedding ei ej).measurableEmbedding.measurableSet_image'
    Subtype.val_injective
    (MeasurableEmbedding.subtype_coe ei.val.open_source.measurableSet).measurableSet_image' _

theorem overlapMeasure_eq_comap_right (area : Measure M) (ei ej : DirectionChart M) :
    overlapMeasure area ei ej = (sourceMeasure area ej).comap (overlapRight ei ej) := by
  symm
  exact Measure.comap_comap
    (overlapRight_isOpenEmbedding ei ej).measurableEmbedding.measurableSet_image'
    Subtype.val_injective
    (MeasurableEmbedding.subtype_coe ej.val.open_source.measurableSet).measurableSet_image' _

theorem ae_overlapLeft (area : Measure M) (ei ej : DirectionChart M)
    {P : ei.val.source → Prop} (hP : ∀ᵐ x ∂sourceMeasure area ei, P x) :
    ∀ᵐ p ∂overlapMeasure area ei ej, P (overlapLeft ei ej p) := by
  apply (overlapLeft_isOpenEmbedding ei ej).measurableEmbedding.ae_map_iff.mp
  rw [overlapMeasure_eq_comap_left,
    (overlapLeft_isOpenEmbedding ei ej).measurableEmbedding.map_comap]
  exact ae_restrict_of_ae hP

theorem ae_overlapRight (area : Measure M) (ei ej : DirectionChart M)
    {P : ej.val.source → Prop} (hP : ∀ᵐ x ∂sourceMeasure area ej, P x) :
    ∀ᵐ p ∂overlapMeasure area ei ej, P (overlapRight ei ej p) := by
  apply (overlapRight_isOpenEmbedding ei ej).measurableEmbedding.ae_map_iff.mp
  rw [overlapMeasure_eq_comap_right,
    (overlapRight_isOpenEmbedding ei ej).measurableEmbedding.map_comap]
  exact ae_restrict_of_ae hP

theorem sourceMeasure_isOpenPos (h : OrientedFlatAtlas M) (μ : FlatMeasures h)
    (e : DirectionChart M) : Measure.IsOpenPosMeasure (sourceMeasure μ.area e) := by
  have hpre : parallelChartBaseMap e ⁻¹' e.val.target = Set.univ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact e.val.map_source p.property
  have hm := congrArg (fun ν : Measure Plane => ν.comap (parallelChartBaseMap e))
    (parallelChartBaseMap_map_measure h μ e)
  rw [(parallelChartBaseMap_measurableEmbedding e).comap_map,
    (parallelChartBaseMap_measurableEmbedding e).comap_restrict, hpre,
    Measure.restrict_univ] at hm
  rw [show sourceMeasure μ.area e = (volume : Measure Plane).comap (parallelChartBaseMap e)
    from hm]
  exact Measure.IsOpenPosMeasure.comap (volume : Measure Plane) e.val.isOpenEmbedding_restrict

/-- Local constant source norms agree pointwise on every actual chart overlap. -/
theorem source_norm_overlap (h : OrientedFlatAtlas M) (μ : FlatMeasures h)
    (f : DirectionBundle h → ℂ) (j : ℤ)
    (b : (e : DirectionChart M) → e.val.source → ℝ)
    (hb : ∀ e, IsLocallyConstant (b e))
    (hbae : ∀ e, b e =ᵐ[sourceMeasure μ.area e]
      (fun p => ‖chartCoeff h f e j (e.val p.val)‖)) :
    ∀ (ei ej : DirectionChart M) (p : ↥(ei.val.source ∩ ej.val.source)),
      b ei (overlapLeft ei ej p) = b ej (overlapRight ei ej p) := by
  intro ei ej p
  letI : Measure.IsOpenPosMeasure (sourceMeasure μ.area ei) := sourceMeasure_isOpenPos h μ ei
  letI : Measure.IsOpenPosMeasure (overlapMeasure μ.area ei ej) := by
    rw [overlapMeasure_eq_comap_left]
    exact Measure.IsOpenPosMeasure.comap (sourceMeasure μ.area ei)
      (overlapLeft_isOpenEmbedding ei ej)
  have hi := ae_overlapLeft μ.area ei ej (hbae ei)
  have hj := ae_overlapRight μ.area ei ej (hbae ej)
  have heq : (fun q => b ei (overlapLeft ei ej q)) =ᵐ[overlapMeasure μ.area ei ej]
      (fun q => b ej (overlapRight ei ej q)) := by
    filter_upwards [hi, hj] with q hqi hqj
    rw [hqi, hqj]
    exact chartCoeff_norm_overlap h f ei ej j q.val q.property.1 q.property.2
  exact congrFun (Measure.eq_of_ae_eq heq
    ((hb ei).continuous.comp (overlapLeft_isOpenEmbedding ei ej).continuous)
    ((hb ej).continuous.comp (overlapRight_isOpenEmbedding ei ej).continuous)) p

/-- Pure topological gluing after actual pointwise compatibility. -/
theorem source_norm_glue (b : (e : DirectionChart M) → e.val.source → ℝ)
    (hb : ∀ e, IsLocallyConstant (b e))
    (ho : ∀ (ei ej : DirectionChart M) (p : ↥(ei.val.source ∩ ej.val.source)),
      b ei (overlapLeft ei ej p) = b ej (overlapRight ei ej p)) :
    ∃ g : M → ℝ, IsLocallyConstant g ∧
      ∀ (e : DirectionChart M) (p : e.val.source), g p.val = b e p := by
  let chart (x : M) : DirectionChart M := ⟨chartAt Plane x, chart_mem_atlas Plane x⟩
  let g (x : M) : ℝ := b (chart x) ⟨x, mem_chart_source Plane x⟩
  have hg (e : DirectionChart M) (p : e.val.source) : g p.val = b e p := by
    exact ho (chart p.val) e ⟨p.val, mem_chart_source Plane p.val, p.property⟩
  refine ⟨g, ?_, hg⟩
  apply (IsLocallyConstant.iff_exists_open g).mpr
  intro x
  let e := chart x
  let q : e.val.source := ⟨x, mem_chart_source Plane x⟩
  obtain ⟨U, hU, hq, hconst⟩ := (hb e).exists_open q
  let V : Set M := (Subtype.val : e.val.source → M) '' U
  have hV : IsOpen V := e.val.open_source.isOpenEmbedding_subtypeVal.isOpenMap U hU
  refine ⟨V, hV, ⟨q, hq, rfl⟩, ?_⟩
  rintro y ⟨r, hr, rfl⟩
  rw [hg e r, hg e q]
  exact hconst r hr

/-- Actual local constant coefficient representatives determine a single
real locally constant norm on the genuine surface. -/
theorem norm_glue (h : OrientedFlatAtlas M) (μ : FlatMeasures h)
    (f : DirectionBundle h → ℂ) (j : ℤ)
    (a : DirectionChart M → Plane → ℂ)
    (hae : ∀ e, chartCoeff h f e j =ᵐ[(volume : Measure Plane).restrict e.val.target] a e)
    (hloc : ∀ e, ∀ x ∈ e.val.target, ∃ V : Set Plane,
      IsOpen V ∧ x ∈ V ∧ V ⊆ e.val.target ∧ ∀ y ∈ V, a e y = a e x) :
    ∃ g : M → ℝ, IsLocallyConstant g ∧
      ∀ e : DirectionChart M,
        (fun z => ‖chartCoeff h f e j z‖) =ᵐ[(volume : Measure Plane).restrict e.val.target]
          (fun z => g (e.val.symm z)) := by
  let b (e : DirectionChart M) (p : e.val.source) : ℝ := ‖a e (e.val p.val)‖
  have hb (e : DirectionChart M) : IsLocallyConstant (b e) := by
    apply (IsLocallyConstant.iff_exists_open (b e)).mpr
    intro p
    obtain ⟨V, hV, hpV, _, hconst⟩ := hloc e (e.val p.val) (e.val.map_source p.property)
    refine ⟨parallelChartBaseMap e ⁻¹' V,
      hV.preimage e.val.continuousOn_toFun.restrict, hpV, ?_⟩
    intro q hq
    exact congrArg norm (hconst (e.val q.val) hq)
  have hbae (e : DirectionChart M) : b e =ᵐ[sourceMeasure μ.area e]
      (fun p => ‖chartCoeff h f e j (e.val p.val)‖) := by
    have hm : MeasurePreserving (parallelChartBaseMap e) (sourceMeasure μ.area e)
        ((volume : Measure Plane).restrict e.val.target) :=
      ⟨(parallelChartBaseMap_measurableEmbedding e).measurable,
        parallelChartBaseMap_map_measure h μ e⟩
    filter_upwards [hm.quasiMeasurePreserving.ae_eq_comp (hae e)] with p hp
    exact (congrArg norm hp).symm
  obtain ⟨g, hgloc, hg⟩ := source_norm_glue b hb (source_norm_overlap h μ f j b hb hbae)
  refine ⟨g, hgloc, ?_⟩
  intro e
  filter_upwards [hae e, ae_restrict_mem e.val.open_target.measurableSet] with z hz hzT
  have hgz := hg e ⟨e.val.symm z, e.val.map_target hzT⟩
  change g (e.val.symm z) = ‖a e (e.val (e.val.symm z))‖ at hgz
  rw [e.val.right_inv hzT] at hgz
  exact (congrArg norm hz).trans hgz.symm

#print axioms source_norm_overlap
#print axioms source_norm_glue
#print axioms norm_glue
end Q32.FlatSurface.ParallelNormGlue
