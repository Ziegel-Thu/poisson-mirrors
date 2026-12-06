import GeometryFoldSequentialCompactness
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Properness of the finite mirror component completion

Compactness of physical-position inverse images comes first.  We approximate
completion points by canonical points, and use the actual finite-mirror
sequential compactness theorem on their physical positions.  Properness then
follows by enclosing each completion closed ball in a compact position inverse
image; no compactness is inferred from the Lipschitz bound alone.
-/

open Set Filter
open scoped Topology

namespace Q32Legacy.MirrorEnvironment

/-- The canonical range is dense, with a prescribed vanishing error. -/
private theorem exists_dense_sequence (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (z : ℕ → IntrinsicCompletion U) :
    ∃ x : ℕ → IntrinsicDomain U, ∀ n,
      dist (intrinsicCompletionInclusion U (x n)) (z n) < 1 / ((n : ℝ) + 1) := by
  have h : ∀ n : ℕ, ∃ x : IntrinsicDomain U,
      dist (intrinsicCompletionInclusion U x) (z n) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨x, hx⟩ := (intrinsicCompletionInclusion_denseRange U).exists_dist_lt (z n) hpos
    exact ⟨x, by simpa only [dist_comm] using hx⟩
  exact ⟨fun n => Classical.choose (h n), fun n => Classical.choose_spec (h n)⟩

/-- A strictly increasing subsequence preserves the vanishing approximation error. -/
private theorem transfer_subseq
    {X : Type*} [PseudoMetricSpace X]
    (x y : ℕ → X) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (ξ : X)
    (hxy : ∀ n, dist (x n) (y n) ≤ 1 / ((n : ℝ) + 1))
    (hx : Tendsto (fun n => x (ψ n)) atTop (𝓝 ξ)) :
    Tendsto (fun n => y (ψ n)) atTop (𝓝 ξ) := by
  have herror : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hdist : Tendsto (fun n => dist (x (ψ n)) (y (ψ n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => hxy (ψ n))
      (herror.comp hψ.tendsto_atTop)
  exact hx.congr_dist hdist

/-- Every compact set of actual physical positions has compact inverse image. -/
theorem isCompact_position_preimage (E : Q32Legacy.MirrorEnvironment) [Finite E.Index]
    (hE : Q32Legacy.GeneralPosition E) (q : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))]
    (K : Set Q32Legacy.Plane) (hK : IsCompact K) :
    IsCompact (Q32Legacy.intrinsicCompletionPosition (Q32Legacy.vacantComponent E q) ⁻¹' K) := by
  let U := Q32Legacy.vacantComponent E q
  apply IsSeqCompact.isCompact
  intro z hz
  obtain ⟨p, hp, φ, hφ, hφlim⟩ := hK.tendsto_subseq
    (x := fun n => intrinsicCompletionPosition U (z n)) (fun n => hz n)
  obtain ⟨x, hx⟩ := exists_dense_sequence U (fun n => z (φ n))
  have herr : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hdist : Tendsto (fun n => dist (intrinsicCompletionPosition U (z (φ n)))
      (intrinsicDomainPosition U (x n))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) _ herr
    intro n
    calc
      dist (intrinsicCompletionPosition U (z (φ n))) (intrinsicDomainPosition U (x n)) =
          dist (intrinsicCompletionPosition U (z (φ n)))
            (intrinsicCompletionPosition U (intrinsicCompletionInclusion U (x n))) := by
              rw [intrinsicCompletionPosition_inclusion]
      _ ≤ dist (z (φ n)) (intrinsicCompletionInclusion U (x n)) := by
        simpa using (intrinsicCompletionPosition_lipschitz U).dist_le_mul (z (φ n))
          (intrinsicCompletionInclusion U (x n))
      _ ≤ 1 / ((n : ℝ) + 1) := by
        rw [dist_comm]
        exact le_of_lt (hx n)
  have hxpos : Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (𝓝 p) :=
    (show Tendsto (fun n => intrinsicCompletionPosition U (z (φ n))) atTop (𝓝 p) from
      hφlim).congr_dist hdist
  obtain ⟨ψ, hψ, ξ, hξ, hξpos⟩ :=
    E.exists_completion_subseq_of_position_tendsto hE q x p hxpos
  have hzlim : Tendsto (fun n => z (φ (ψ n))) atTop (𝓝 ξ) :=
    transfer_subseq (fun n => intrinsicCompletionInclusion U (x n))
      (fun n => z (φ n)) ψ hψ ξ (fun n => (hx n).le) hξ
  have hclosed : IsClosed (intrinsicCompletionPosition U ⁻¹' K) :=
    hK.isClosed.preimage (intrinsicCompletionPosition_continuous U)
  refine ⟨ξ, ?_, φ ∘ ψ, hφ.comp hψ, hzlim⟩
  exact hclosed.mem_of_tendsto hzlim (Filter.Eventually.of_forall (fun n => hz (φ (ψ n))))

/-- Properness is obtained from compact position inverse images, not conversely. -/
theorem completionProperSpace (E : Q32Legacy.MirrorEnvironment) [Finite E.Index]
    (hE : Q32Legacy.GeneralPosition E) (q : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))] :
    ProperSpace (Q32Legacy.IntrinsicCompletion (Q32Legacy.vacantComponent E q)) := by
  constructor
  intro a r
  apply (E.isCompact_position_preimage hE q
    (Metric.closedBall (intrinsicCompletionPosition (vacantComponent E q) a) r)
    (isCompact_closedBall _ _)).of_isClosed_subset Metric.isClosed_closedBall
  intro b hb
  change dist (intrinsicCompletionPosition (vacantComponent E q) b)
    (intrinsicCompletionPosition (vacantComponent E q) a) ≤ r
  calc
    dist (intrinsicCompletionPosition (vacantComponent E q) b)
        (intrinsicCompletionPosition (vacantComponent E q) a) ≤ dist b a := by
      simpa using (intrinsicCompletionPosition_lipschitz (vacantComponent E q)).dist_le_mul b a
    _ ≤ r := hb

#print axioms exists_dense_sequence
#print axioms transfer_subseq
#print axioms isCompact_position_preimage
#print axioms completionProperSpace

end Q32Legacy.MirrorEnvironment

namespace Q32Legacy

/-- The unique proper-space instance for a finite general-position component. -/
noncomputable instance mirrorCompletionProperSpace
    (E : Q32Legacy.MirrorEnvironment) [Finite E.Index] [Fact (Q32Legacy.GeneralPosition E)]
    (q : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))] :
    ProperSpace (Q32Legacy.IntrinsicCompletion (Q32Legacy.vacantComponent E q)) :=
  E.completionProperSpace Fact.out q

#print axioms mirrorCompletionProperSpace

section InstanceCheck
variable (E : Q32Legacy.MirrorEnvironment) [Finite E.Index] [Fact (Q32Legacy.GeneralPosition E)]
    (q : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))]

#synth ProperSpace (Q32Legacy.IntrinsicCompletion (Q32Legacy.vacantComponent E q))
end InstanceCheck

end Q32Legacy
