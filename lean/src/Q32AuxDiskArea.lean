import Q32AuxDiskMeasureChange
import ParallelChartMeasure

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Q32.FlatSurface.FourierParallel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M]

private def chartForward (e : OpenPartialHomeomorph M Plane) (x : M) : Plane := by
  classical
  exact if x ∈ e.source then e x else 0

private theorem chartForward_measurable (e : OpenPartialHomeomorph M Plane) :
    Measurable (chartForward e) := by
  classical
  exact e.continuousOn.restrict.measurable.dite (g := fun _ => 0) measurable_const
    e.open_source.measurableSet

private theorem chartForward_eq (e : OpenPartialHomeomorph M Plane) (x : M)
    (hx : x ∈ e.source) : chartForward e x = e x := by simp [chartForward,hx]

private theorem chartForward_map_eq (e : OpenPartialHomeomorph M Plane)
    (μ : Measure M) : Measure.map (chartForward e) (μ.restrict e.source) =
      Measure.map e (μ.restrict e.source) :=
  Measure.map_congr ((ae_restrict_mem e.open_source.measurableSet).mono (chartForward_eq e))

theorem auxDisk_openGerm_preimage
    (c : AuxFlatChart M) (e : DirectionChart M) (W : Set Plane)
    (hWs : W ⊆ (c.val.symm.trans e.val).source)
    (A : OrientedRigidMotion)
    (hA : EqOn (c.val.symm.trans e.val) A.apply W) :
    c.val.source ∩ c.val ⁻¹' W = e.val.source ∩ e.val ⁻¹' (A.apply '' W) := by
  have hWc : W ⊆ c.val.target := fun _ hw => (hWs hw).1
  ext x
  constructor
  · intro hx
    have h := (hWs hx.2).2
    change c.val.symm (c.val x) ∈ e.val.source at h
    have he : x ∈ e.val.source := by simpa only [c.val.left_inv hx.1] using h
    refine ⟨he,⟨c.val x,hx.2,?_⟩⟩
    rw [← hA hx.2]
    change e.val (c.val.symm (c.val x)) = e.val x
    rw [c.val.left_inv hx.1]
  · rintro ⟨he,z,hz,hzx⟩
    have hx' : c.val.symm z ∈ e.val.source := (hWs hz).2
    have hc' : c.val.symm z ∈ c.val.source := c.val.map_target (hWc hz)
    have hm := hA hz
    change e.val (c.val.symm z) = A.apply z at hm
    have hex : c.val.symm z = x := e.val.injOn hx' he (hm.trans hzx)
    refine ⟨hex ▸ hc', ?_⟩
    change c.val x ∈ W
    rwa [← hex, c.val.right_inv (hWc hz)]

/-- Local area comparison on a common disk and production chart germ. -/
theorem auxDisk_area_restrict_germ (h : OrientedFlatAtlas M) (μ : FlatMeasures h)
    (c : AuxFlatChart M) (e : DirectionChart M) (W : Set Plane) (hW : IsOpen W)
    (hWs : W ⊆ (c.val.symm.trans e.val).source)
    (A : OrientedRigidMotion)
    (hA : EqOn (c.val.symm.trans e.val) A.apply W) :
    (Measure.map c.val (μ.area.restrict c.val.source)).restrict W =
      (volume : Measure Plane).restrict W := by
  let U := c.val.source ∩ c.val ⁻¹' W
  let V := A.apply '' W
  have hU : IsOpen U := c.val.isOpen_inter_preimage hW
  have hV : IsOpen V := A.toIsometryEquiv.toHomeomorph.isOpenMap _ hW
  have hWc : W ⊆ c.val.target := fun _ hw => (hWs hw).1
  have hVt : V ⊆ e.val.target := by
    rintro _ ⟨z,hz,rfl⟩
    rw [← hA hz]
    exact e.val.map_source (hWs hz).2
  have hUE : U = e.val.source ∩ e.val ⁻¹' V := auxDisk_openGerm_preimage c e W hWs A hA
  have hcpre : c.val.source ∩ chartForward c.val ⁻¹' W = U := by
    ext x
    constructor <;> intro hx
    · exact ⟨hx.1, by simpa only [Set.mem_preimage, chartForward_eq c.val x hx.1] using hx.2⟩
    · exact ⟨hx.1, by simpa only [Set.mem_preimage, chartForward_eq c.val x hx.1] using hx.2⟩
  have hepre : e.val.source ∩ chartForward e.val ⁻¹' V = U := by
    rw [hUE]
    ext x
    constructor <;> intro hx
    · exact ⟨hx.1, by simpa only [Set.mem_preimage, chartForward_eq e.val x hx.1] using hx.2⟩
    · exact ⟨hx.1, by simpa only [Set.mem_preimage, chartForward_eq e.val x hx.1] using hx.2⟩
  rw [← chartForward_map_eq c.val, Measure.restrict_map (chartForward_measurable c.val)
    hW.measurableSet, Measure.restrict_restrict ((chartForward_measurable c.val) hW.measurableSet),
    inter_comm, hcpre]
  apply (A.toIsometryEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding).map_injective
  change Measure.map A.apply (Measure.map (chartForward c.val) (μ.area.restrict U)) =
    Measure.map A.apply ((volume : Measure Plane).restrict W)
  rw [Measure.map_map (orientedRigid_measurePreserving A).measurable (chartForward_measurable c.val)]
  have hlocal : A.apply ∘ chartForward c.val =ᵐ[μ.area.restrict U] chartForward e.val := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    have he := (show x ∈ U from hx)
    rw [hUE] at he
    change A.apply (chartForward c.val x) = chartForward e.val x
    rw [chartForward_eq c.val x hx.1, chartForward_eq e.val x he.1, ← hA hx.2]
    change e.val (c.val.symm (c.val x)) = e.val x
    rw [c.val.left_inv hx.1]
  rw [Measure.map_congr hlocal, ← hepre, inter_comm,
    ← Measure.restrict_restrict ((chartForward_measurable e.val) hV.measurableSet),
    ← Measure.restrict_map (chartForward_measurable e.val) hV.measurableSet,
    chartForward_map_eq e.val, flatMeasures_area_map_chart h μ e,
    Measure.restrict_restrict hV.measurableSet, inter_eq_left.mpr hVt]
  nth_rw 1 [← (orientedRigid_measurePreserving A).map_eq]
  rw [Measure.restrict_map (orientedRigid_measurePreserving A).measurable hV.measurableSet]
  rw [show A.apply ⁻¹' V = W from A.isometry.injective.preimage_image W]

/-- Area descends to true plane volume on the entire aux disk, by a countable
cover of local oriented-rigid comparisons to the old production charts. -/
theorem auxDisk_area_map (h : OrientedFlatAtlas M) (μ : FlatMeasures h)
    (c : AuxFlatChart M) :
    Measure.map c.val (μ.area.restrict c.val.source) = (volume : Measure Plane).restrict c.val.target := by
  classical
  let C := c.val.target
  let ν := Measure.map c.val (μ.area.restrict c.val.source)
  let η := (volume : Measure Plane).restrict C
  have hg (z : C) : ∃ W : Set Plane, IsOpen W ∧ z.val ∈ W ∧ W ⊆ C ∧
      ν.restrict W = η.restrict W := by
    let p := c.val.symm z.val
    let e : DirectionChart M := ⟨chartAt Plane p, chart_mem_atlas _ _⟩
    have he : p ∈ e.val.source := mem_chart_source _ _
    have hz : z.val ∈ (c.val.symm.trans e.val).source := ⟨z.property,he⟩
    obtain ⟨W,hW,hzW,hWs,A,hA⟩ := c.property e z.val hz
    have hsub : W ⊆ C := fun _ hw => (hWs hw).1
    refine ⟨W,hW,hzW,hsub,?_⟩
    have hh := auxDisk_area_restrict_germ h μ c e W hW hWs A hA
    change ν.restrict W = ((volume : Measure Plane).restrict C).restrict W
    rwa [Measure.restrict_restrict hW.measurableSet, inter_eq_left.mpr hsub]
  choose W hW hzW hWC hν using hg
  have hC : (⋃ z, W z) = C := subset_antisymm (iUnion_subset hWC) (fun z hz => mem_iUnion.mpr
    ⟨⟨z,hz⟩,hzW ⟨z,hz⟩⟩)
  obtain ⟨I,hI,hu⟩ := TopologicalSpace.isOpen_iUnion_countable W hW
  have hνC : ν.restrict C = ν := by
    change (Measure.map c.val (μ.area.restrict c.val.source)).restrict C = _
    rw [← chartForward_map_eq c.val, Measure.restrict_map (chartForward_measurable c.val)
      c.val.open_target.measurableSet]
    have hself : (μ.area.restrict c.val.source).restrict (chartForward c.val ⁻¹' C) =
        μ.area.restrict c.val.source := by
      apply Measure.restrict_eq_self_of_ae_mem
      filter_upwards [ae_restrict_mem c.val.open_source.measurableSet] with x hx
      change chartForward c.val x ∈ C
      rw [chartForward_eq c.val x hx]
      exact c.val.map_source hx
    rw [hself, chartForward_map_eq c.val]
  have hEtaC : η.restrict C = η := by
    change ((volume : Measure Plane).restrict C).restrict C = _
    rw [Measure.restrict_restrict c.val.open_target.measurableSet, inter_self]
  have hres := (Measure.restrict_biUnion_congr (μ := ν) (ν := η) hI).mpr (fun z _ => hν z)
  rwa [hu,hC,hνC,hEtaC] at hres

#print axioms auxDisk_area_map
#print axioms auxDisk_area_restrict_germ
end Q32.FlatSurface.FourierParallel
