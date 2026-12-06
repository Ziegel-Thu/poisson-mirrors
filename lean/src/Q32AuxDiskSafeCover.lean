import Q32AuxDiskDirection
import FourierParallelConeDisks
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

noncomputable section
open Set MeasureTheory
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- In a fixed compact completed-base set every safe point has a production-
compatible disk or original chart covering its full 4δ ambient neighborhood.
No regularity across the omitted cone tips is asserted. -/
theorem compact_auxDisk_safeCover (surface : EuclideanConeSurface X sing)
    (hsing : sing.Nonempty) (K : Set X) (hK : IsCompact K) :
    ∃ A ε : ℝ, 0 < A ∧ 0 < ε ∧
      ∀ (x : RegularPart X sing), x.val ∈ K → ∀ δ : ℝ, 0 < δ → δ < ε →
        A * δ < Metric.infDist x.val (↑sing : Set X) →
        ∃ c : AuxFlatChart (RegularPart X sing),
          ∀ p : RegularPart X sing, p.val ∈ Metric.ball x.val (4*δ) → p ∈ c.val.source := by
  let N : Set X := ⋃ p : {z : X // z ∈ sing}, Metric.ball p.val ((surface.cone p).radius / 2)
  let B := K \ N
  have hN : IsOpen N := isOpen_iUnion (fun _ => Metric.isOpen_ball)
  have hB : IsCompact B := hK.diff hN
  have hBs : B ⊆ Set.range (Subtype.val : RegularPart X sing → X) := by
    intro z hz
    have hnot : z ∉ sing := fun h => hz.2
      (mem_iUnion.mpr ⟨⟨z,h⟩,Metric.mem_ball_self (half_pos (surface.cone ⟨z,h⟩).radius_pos)⟩)
    exact ⟨⟨z,hnot⟩,rfl⟩
  let Breg : Set (RegularPart X sing) := Subtype.val ⁻¹' B
  have hBr : IsCompact Breg :=
    Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
      rw [show Subtype.val '' Breg = B from Set.image_preimage_eq_of_subset hBs]
      exact hB)
  have hcov : Breg ⊆ ⋃ e : DirectionChart (RegularPart X sing), e.val.source := by
    intro x _
    exact mem_iUnion.mpr ⟨⟨chartAt Plane x,chart_mem_atlas _ _⟩,mem_chart_source _ _⟩
  obtain ⟨r,hr,hfar⟩ := lebesgue_number_lemma_of_metric hBr
    (fun e : DirectionChart (RegularPart X sing) => e.val.open_source) hcov
  obtain ⟨A,hA,hnear⟩ := cone_nearby_safe_scale surface hsing
  refine ⟨A,r/4,hA,by positivity,?_⟩
  intro x hx δ hδ hε hs
  by_cases hn : x.val ∈ N
  · obtain ⟨p,hp⟩ := mem_iUnion.mp hn
    obtain ⟨hi,⟨I⟩⟩ := hnear p x.val δ hδ hs hp
    obtain ⟨d, hsrc, _, _, hcomp⟩ :=
      metricDisk_oriented_auxChart surface x (4*δ) (by positivity) hi I
    refine ⟨⟨d,hcomp⟩,?_⟩
    intro q hq
    exact hsrc.symm ▸ hq
  · obtain ⟨e,he⟩ := hfar x ⟨hx,hn⟩
    refine ⟨⟨e.val, fun f => orientedFlatAtlas_transition_locallyRigid surface.regularFlat
      e.property f.property⟩, ?_⟩
    intro q hq
    apply he
    exact Metric.ball_subset_ball (by linarith : 4 * δ ≤ r) hq

#print axioms compact_auxDisk_safeCover
end Q32.FlatSurface.FourierParallel
