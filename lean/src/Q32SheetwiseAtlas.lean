import Q32RigidChartDetermination

noncomputable section
open Set
namespace Q32.FlatSurface

variable {X : Type*} [MetricSpace X]

/-- Certificates refer to actual open parts of the two sheets and one fixed
unfolded coordinate convention on each of them. No coherence is assumed. -/
structure Q32SheetwiseChart (D : Bool → Set X) (coord : Bool → X → Plane) where
  chart : OpenPartialHomeomorph X Plane
  localIso : ∀ x ∈ chart.source, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ chart.source ∧
    Isometry (fun y : V => chart y.val)
  sheetMotion : Bool → OrientedRigidMotion
  sheetFormula : ∀ b : Bool, ∀ x ∈ chart.source ∩ D b, chart x = (sheetMotion b).apply (coord b x)

theorem q32_sheetwise_transition {D : Bool → Set X} {coord : Bool → X → Plane}
    (hD : ∀ b, IsOpen (D b)) (hDense : Dense (⋃ b, D b))
    (A B : Q32SheetwiseChart D coord) :
    LocallyOrientedRigid (A.chart.symm.trans B.chart) (A.chart.symm.trans B.chart).source := by
  intro p hp
  have hp' : p ∈ A.chart.target ∧ A.chart.symm p ∈ B.chart.source := by
    simpa only [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
      mem_inter_iff,mem_preimage] using hp
  let z := A.chart.symm p
  have hza : z ∈ A.chart.source := A.chart.map_target hp'.1
  obtain ⟨VA,hVA,hAz,hVAa,hAi⟩ := A.localIso z hza
  obtain ⟨VB,hVB,hBz,hVBb,hBi⟩ := B.localIso z hp'.2
  let V := VA ∩ VB
  have hV : IsOpen V := hVA.inter hVB
  have hzV : z ∈ V := ⟨hAz,hBz⟩
  let O := A.chart '' V
  have hO : IsOpen O := A.chart.isOpen_image_of_subset_source hV (fun _ h => hVAa h.1)
  have hpO : p ∈ O := ⟨z,hzV,A.chart.right_inv hp'.1⟩
  have hOs : O ⊆ (A.chart.symm.trans B.chart).source := by
    rintro _ ⟨x,hx,rfl⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨A.chart.map_source (hVAa hx.1),by
      change A.chart.symm (A.chart x) ∈ B.chart.source
      rw [A.chart.left_inv (hVAa hx.1)]
      exact hVBb hx.2⟩
  have hIso : Isometry (fun x : O => (A.chart.symm.trans B.chart) x.val) := by
    apply Isometry.of_dist_eq
    rintro ⟨_,x,hx,rfl⟩ ⟨_,y,hy,rfl⟩
    change dist (B.chart (A.chart.symm (A.chart x))) (B.chart (A.chart.symm (A.chart y))) =
      dist (A.chart x) (A.chart y)
    rw [A.chart.left_inv (hVAa hx.1),A.chart.left_inv (hVAa hy.1)]
    exact (hBi.dist_eq ⟨x,hx.2⟩ ⟨y,hy.2⟩).trans (hAi.dist_eq ⟨x,hx.1⟩ ⟨y,hy.1⟩).symm
  obtain ⟨w,hwD,hwV⟩ := hDense.exists_mem_open hV ⟨z,hzV⟩
  obtain ⟨b,hwb⟩ := mem_iUnion.mp hwD
  let W := A.chart '' (V ∩ D b)
  have hW : IsOpen W :=
    A.chart.isOpen_image_of_subset_source (hV.inter (hD b)) (fun _ hh => hVAa hh.1.1)
  have hWV : W ⊆ O := image_mono inter_subset_left
  have hnW : W.Nonempty := ⟨A.chart w,w,⟨hwV,hwb⟩,rfl⟩
  let g := (B.sheetMotion b).comp (A.sheetMotion b).symm
  have hg : EqOn (A.chart.symm.trans B.chart) g.apply W := by
    rintro _ ⟨x,⟨hxV,hxD⟩,rfl⟩
    change B.chart (A.chart.symm (A.chart x)) = g.apply (A.chart x)
    rw [A.chart.left_inv (hVAa hxV.1),
      B.sheetFormula b x ⟨hVBb hxV.2,hxD⟩,A.sheetFormula b x ⟨hVAa hxV.1,hxD⟩]
    simp [g]
  exact ⟨O,hO,hpO,hOs,g,q32_isometry_agrees_rigid_on_patch hIso hWV hW hnW g hg⟩

#print axioms q32_sheetwise_transition
end Q32.FlatSurface
