import Q32ActualEndCharts

noncomputable section
open Classical Set Topology
namespace Q32Legacy
open Q32.FlatSurface

variable (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index] [Fact (GeneralPosition E)]
    (q : Plane) [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]

abbrev Q32ActualSheetwiseChart :=
  Q32SheetwiseChart (q32_sheetRegion E q) (q32_sheetCoord E q)

theorem q32_actualSheetwiseChart_cover (x : Q32DoubleRegular E q) :
    ∃ A : Q32ActualSheetwiseChart E q, x ∈ A.chart.source := by
  by_cases hL : x ∈ q32_sheetRegion E q true
  · exact ⟨q32_actualSheetChart E q true,q32_actualSheetBaseChart_source E q true ▸ hL⟩
  by_cases hR : x ∈ q32_sheetRegion E q false
  · exact ⟨q32_actualSheetChart E q false,q32_actualSheetBaseChart_source E q false ▸ hR⟩
  exact q32_actualSeamChart_exists E q x hL hR

@[reducible]
def q32_actualMirrorCharted : ChartedSpace Plane (Q32DoubleRegular E q) where
  atlas := range (fun A : Q32ActualSheetwiseChart E q => A.chart)
  chartAt x := (q32_actualSheetwiseChart_cover E q x).choose.chart
  mem_chart_source x := (q32_actualSheetwiseChart_cover E q x).choose_spec
  chart_mem_atlas _ := mem_range_self _

theorem q32_actualMirrorOriented :
    letI := q32_actualMirrorCharted E q
    Q32.FlatSurface.OrientedFlatAtlas (Q32DoubleRegular E q) := by
  letI := q32_actualMirrorCharted E q
  refine ⟨?_⟩
  rintro _ _ ⟨A,rfl⟩ ⟨B,rfl⟩
  exact (Q32.FlatSurface.mem_orientedRigidGroupoid_iff _).mpr
    (q32_sheetwise_transition (q32_sheetRegion_open E q) (q32_sheetRegion_dense E q) A B)

theorem q32_actualMirrorLocalMetric :
    letI := q32_actualMirrorCharted E q
    ∀ e ∈ atlas Plane (Q32DoubleRegular E q), ∀ x ∈ e.source,
      ∃ V : Set (Q32DoubleRegular E q), IsOpen V ∧ x ∈ V ∧ V ⊆ e.source ∧
        Isometry (fun y : V => e y) := by
  letI := q32_actualMirrorCharted E q
  rintro _ ⟨A,rfl⟩
  exact A.localIso

def q32_endSide (i : Fin 2) : Bool := decide (i.val = 0)

theorem q32_endSide_bij : Function.Bijective q32_endSide := by decide

def q32_actualMirrorEnds
    (hU : ¬ Bornology.IsBounded (vacantComponent E q)) :
    letI := q32_actualMirrorCharted E q
    PlaneEnds (MirrorDouble E q) (q32_actualDoubleSingular E q) := by
  letI := q32_actualMirrorCharted E q
  let hE := E.exists_exterior_completion_end (Fact.out : GeneralPosition E) q hU
  let R := hE.choose
  have hR : 0 < R := hE.choose_spec.1
  have hmir : E.mirrors ⊆ Metric.closedBall (0:Plane) R := hE.choose_spec.2.1
  have hA : mirrorExterior R ⊆ vacantComponent E q := hE.choose_spec.2.2.1
  let A := q32_actualEndChart E q R
  refine {
    count := 2
    count_pos := by decide
    core := mirrorDoubleFold E q ⁻¹' Metric.closedBall (0:Plane) R
    core_compact := mirrorDouble_isCompact_fold_preimage E q _ (isCompact_closedBall _ _)
    singular_in_core := ?_
    chart := fun i => (A (q32_endSide i)).chart
    radius := fun _ => R
    radius_pos := fun _ => hR
    target_eq := fun i => q32_actualEndChart_target E q R (q32_endSide i) hA
    source_disjoint := ?_
    source_cover := ?_
    local_metric := fun i => (A (q32_endSide i)).localIso
    oriented := ?_ }
  · intro x hx
    exact hmir (q32_vertices_subset_mirrors E ((q32_actualDoubleSingular_mem E q x).mp hx))
  · intro i j hij
    have hside : q32_endSide j = !q32_endSide i := by
      have hn := fun he => hij (q32_endSide_bij.1 he)
      cases hi : q32_endSide i <;> cases hj : q32_endSide j <;> simp_all
    change Disjoint ((A (q32_endSide i)).chart.source) ((A (q32_endSide j)).chart.source)
    rw [hside]
    dsimp only [A]
    rw [q32_actualEndChart_source,q32_actualEndChart_source]
    exact (q32_sheetRegion_disjoint E q (q32_endSide i)).mono inter_subset_left inter_subset_left
  · change (⋃ i : Fin 2, (A (q32_endSide i)).chart.source) = _
    have he : (⋃ i : Fin 2, (A (q32_endSide i)).chart.source) = ⋃ b, (A b).chart.source := by
      ext x
      simp only [mem_iUnion]
      exact ⟨fun ⟨i,hi⟩ => ⟨_,hi⟩,fun ⟨b,hb⟩ => by
        obtain ⟨i,hi⟩ := q32_endSide_bij.2 b
        exact ⟨i,hi.symm ▸ hb⟩⟩
    rw [he]
    exact q32_actualEndChart_cover E q R hA
  · rintro i _ ⟨B,rfl⟩
    exact q32_sheetwise_transition (q32_sheetRegion_open E q) (q32_sheetRegion_dense E q) B (A (q32_endSide i))

def q32_actualNonemptyDoubleAtlas (E₀ : Q32.MirrorEnvironment) [Finite E₀.Index]
    [Nonempty (Q32.q32_legacyEnvironment E₀).Index]
    [Fact (GeneralPosition (Q32.q32_legacyEnvironment E₀))]
    (q₀ : Plane)
    [Fact (IsOpen (vacantComponent (Q32.q32_legacyEnvironment E₀) q₀))]
    [Fact (IsConnected (vacantComponent (Q32.q32_legacyEnvironment E₀) q₀))]
    (hU : ¬ Bornology.IsBounded (vacantComponent (Q32.q32_legacyEnvironment E₀) q₀)) :
    Q32.Geometry.Q32NonemptyDoubleAtlas E₀ q₀ := by
  let E' := Q32.q32_legacyEnvironment E₀
  exact ⟨q32_actualMirrorCharted E' q₀,q32_actualMirrorOriented E' q₀,
    q32_actualMirrorLocalMetric E' q₀,q32_actualMirrorEnds E' q₀ hU,
    ⟨q32_actualSheetChart E' q₀ true,rfl⟩⟩

end Q32Legacy

namespace Q32.Geometry

def q32_verifiedAtlasLeaf (E : MirrorEnvironment) [Finite E.Index] (hGP : GeneralPosition E) :
    Q32NonemptyAtlasLeaf E hGP := by
  intro hE q hq hU
  letI : Nonempty (q32_legacyEnvironment E).Index := hE
  letI : Fact (Q32Legacy.GeneralPosition (q32_legacyEnvironment E)) := ⟨q32_legacy_generalPosition E hGP⟩
  letI : Fact (IsOpen (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)) :=
    ⟨(q32_legacyEnvironment E).finite_vacantComponent_isOpen q⟩
  letI : Fact (IsConnected (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q)) :=
    ⟨Q32Legacy.vacantComponent_connected hq⟩
  exact Q32Legacy.q32_actualNonemptyDoubleAtlas E q hU

#print axioms q32_verifiedAtlasLeaf
end Q32.Geometry
