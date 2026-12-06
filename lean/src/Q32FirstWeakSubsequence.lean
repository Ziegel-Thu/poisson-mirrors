import Q32FirstExtractionComposition
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Metrizable.Basic

noncomputable section
open Set MeasureTheory Filter TopologicalSpace
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

/-- One subsequence for a countable family of bounded Hilbert-space
sequences. Different coordinates can have different norm bounds. Work
in the separable closed span of their combined range. -/
theorem q32_countable_innerWeak_subseq {V I : Type*} [Countable I]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (x : ℕ → I → V) (R : I → ℝ) (hb : ∀ n i, ‖x n i‖ ≤ R i) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ g : I → V,
      ∀ i, q32InnerWeak (fun n => x (k n) i) (g i) := by
  let T := Set.range (fun q : ℕ × I => x q.1 q.2)
  let W := (Submodule.span ℂ T).topologicalClosure
  have hT : T.Countable := countable_range _
  have hW : IsSeparable (W : Set V) := hT.isSeparable.span.closure
  letI : SeparableSpace W := hW.separableSpace
  letI : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe
  let y (n : ℕ) (i : I) : W := ⟨x n i, Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨(n,i),rfl⟩)⟩
  let K (i : I) : Set (WeakDual ℂ W) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ W) (R i)
  have hK (i : I) : IsCompact (K i) := WeakDual.isCompact_closedBall _ _
  letI (i : I) : CompactSpace (K i) := isCompact_iff_compactSpace.mp (hK i)
  letI (i : I) : MetrizableSpace (K i) := WeakDual.metrizable_of_isCompact ℂ W _ (hK i)
  let z (n : ℕ) (i : I) : K i :=
    ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℂ W (y n i)), by
      change InnerProductSpace.toDual ℂ W (y n i) ∈ Metric.closedBall 0 (R i)
      rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
      exact hb n i⟩
  obtain ⟨l,k,hk,hz⟩ := (CompactSpace.tendsto_subseq z)
  let g (i : I) : W := (InnerProductSpace.toDual ℂ W).symm (WeakDual.toStrongDual (l i).val)
  refine ⟨k,hk,fun i => (g i : V),fun i w => ?_⟩
  let w₀ : W := W.orthogonalProjectionOnto w
  have ht := ((WeakDual.eval_continuous w₀).comp continuous_subtype_val).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp hz i)
  have ht' : Tendsto (fun n => inner ℂ (y (k n) i) w₀) atTop (𝓝 (inner ℂ (g i) w₀)) := by
    change Tendsto (fun n => InnerProductSpace.toDual ℂ W (y (k n) i) w₀) atTop
      (𝓝 (WeakDual.toStrongDual (l i).val w₀)) at ht
    simpa only [z, g, InnerProductSpace.toDual_symm_apply,
      InnerProductSpace.toDual_apply_apply] using ht
  rw [show (fun n => inner ℂ (y (k n) i) w₀) = (fun n => inner ℂ (x (k n) i) w) from
        funext (fun n => W.inner_orthogonalProjectionOnto_eq_of_mem_left (y (k n) i) w),
      show inner ℂ (g i) w₀ = inner ℂ (g i : V) w from
        W.inner_orthogonalProjectionOnto_eq_of_mem_left (g i) w] at ht'
  have hconj := ht'.star
  change Tendsto (fun n => starRingEnd ℂ (inner ℂ (x (k n) i) w)) atTop
    (𝓝 (starRingEnd ℂ (inner ℂ (g i : V) w))) at hconj
  simpa only [inner_conj_symm] using hconj

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_firstWeakSubseq (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (a E : PhaseL2 surface μ) (K : Set X) (H : ℝ) (m : ℤ) :
    Q32FirstWeakSubseqLeaf surface μ F a E K H m := by
  intro C s _ _ S
  let I := Option (ℤ ⊕ ℤ)
  let x (n : ℕ) : I → PhaseL2 surface μ
    | none => S.smooth n
    | some (.inl j) => S.P n j
    | some (.inr j) => S.B' n j
  let R : I → ℝ
    | none => ‖a‖
    | some _ => C / Real.sqrt s
  have hb : ∀ n i, ‖x n i‖ ≤ R i := by
    intro n i
    rcases i with _ | (j | j)
    · exact S.smooth_bdd n
    · exact (S.coeff_bdd n j).1
    · exact (S.coeff_bdd n j).2
  obtain ⟨k,hk,g,hg⟩ := q32_countable_innerWeak_subseq x R hb
  exact ⟨k,hk,g none,fun j => g (some (.inl j)),fun j => g (some (.inr j)),
    hg none,fun j => hg (some (.inl j)),fun j => hg (some (.inr j))⟩

#print axioms q32_countable_innerWeak_subseq
#print axioms q32_firstWeakSubseq
end Q32.FlatSurface.FourierParallel
