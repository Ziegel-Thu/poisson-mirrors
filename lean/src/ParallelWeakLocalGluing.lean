import FlatSurfaceDefs

/-! Local a.e. constants agree on positive-volume open overlaps. A countable
subcover yields one representative on any open domain, including the empty set.
Adapted from the actual final gluing step of AnalysisLocalWeakZeroRepresentative. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Q32.FlatSurface.ParallelWeakLocal

theorem weakZero_glue_constants (Ω : Set ℂ) (hΩ : IsOpen Ω) (f : ℂ → ℂ)
    (hloc : ∀ x ∈ Ω, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Ω ∧
      ∃ c : ℂ, f =ᵐ[(volume : Measure ℂ).restrict (Metric.ball x r)] (fun _ => c)) :
    ∃ g : ℂ → ℂ, f =ᵐ[(volume : Measure ℂ).restrict Ω] g ∧
      ∀ x ∈ Ω, ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ∀ y ∈ V, g y = g x := by
  classical
  choose r hr hsub c hc using fun x : Ω => hloc x x.property
  let B : Ω → Set ℂ := fun x => Metric.ball x (r x)
  have hxB (x : Ω) : (x : ℂ) ∈ B x := Metric.mem_ball_self (hr x)
  have hBopen (x : Ω) : IsOpen (B x) := Metric.isOpen_ball
  have hcompat (x y : Ω) (hy : (y : ℂ) ∈ B x) : c y = c x := by
    let W : Set ℂ := B x ∩ B y
    have hWopen : IsOpen W := (hBopen x).inter (hBopen y)
    have hWpos : 0 < (volume : Measure ℂ) W :=
      hWopen.measure_pos _ ⟨y, hy, hxB y⟩
    have hfx : f =ᵐ[(volume : Measure ℂ).restrict W] (fun _ => c x) :=
      ae_mono (Measure.restrict_mono (inter_subset_left : W ⊆ B x) le_rfl) (hc x)
    have hfy : f =ᵐ[(volume : Measure ℂ).restrict W] (fun _ => c y) :=
      ae_mono (Measure.restrict_mono (inter_subset_right : W ⊆ B y) le_rfl) (hc y)
    have heq : ∀ᵐ z ∂(volume : Measure ℂ).restrict W, c y = c x := by
      filter_upwards [hfx, hfy] with z hzx hzy
      exact hzy.symm.trans hzx
    obtain ⟨z, hz, heq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hWpos.ne' heq
    exact heq
  let g : ℂ → ℂ := fun z => if hz : z ∈ Ω then c ⟨z, hz⟩ else 0
  have hg (x : Ω) (z : ℂ) (hz : z ∈ B x) : g z = c x := by
    have hzΩ : z ∈ Ω := hsub x hz
    simp only [g, dif_pos hzΩ]
    exact hcompat x ⟨z, hzΩ⟩ hz
  refine ⟨g, ?_, ?_⟩
  · obtain ⟨t, htcount, htcover⟩ := TopologicalSpace.isOpen_iUnion_countable B hBopen
    have hΩcover : Ω ⊆ ⋃ x ∈ t, B x := by
      rw [htcover]
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, hxB ⟨z, hz⟩⟩
    have hae : ∀ᵐ z ∂(volume : Measure ℂ).restrict (⋃ x ∈ t, B x), f z = g z := by
      apply (ae_restrict_biUnion_iff B htcount _).2
      intro x hx
      filter_upwards [hc x, self_mem_ae_restrict (hBopen x).measurableSet] with z hz hzB
      exact hz.trans (hg x z hzB).symm
    exact ae_mono (Measure.restrict_mono hΩcover le_rfl) hae
  · intro x hx
    let a : Ω := ⟨x, hx⟩
    refine ⟨B a, hBopen a, hxB a, hsub a, ?_⟩
    intro y hy
    exact (hg a y hy).trans (hg a x (hxB a)).symm

#print axioms weakZero_glue_constants
end Q32.FlatSurface.ParallelWeakLocal
