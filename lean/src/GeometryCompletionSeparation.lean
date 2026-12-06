import GeometryIntrinsicCompletion
import GeometryLocalComponentBarrier

/-! Distinct local components force separation in the intrinsic completion. -/

open Set Filter
open scoped ENNReal

namespace Q32Legacy

/-- Local component barriers persist under the canonical completion limits. -/
theorem completion_dist_lower_of_local_components_ne (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (x y : ℕ → IntrinsicDomain U) (A B : IntrinsicCompletion U) (c : ℂ) (R : ℝ)
    (hx : Filter.Tendsto (fun n => intrinsicDomainPosition U (x n)) Filter.atTop (nhds c))
    (hy : Filter.Tendsto (fun n => intrinsicDomainPosition U (y n)) Filter.atTop (nhds c))
    (hA : Filter.Tendsto (fun n => intrinsicCompletionInclusion U (x n)) Filter.atTop (nhds A))
    (hB : Filter.Tendsto (fun n => intrinsicCompletionInclusion U (y n)) Filter.atTop (nhds B))
    (hlocal : ∀ᶠ n in Filter.atTop,
      intrinsicDomainPosition U (x n) ∈ Metric.ball c R ∧
      intrinsicDomainPosition U (y n) ∈ Metric.ball c R ∧
      connectedComponentIn (U ∩ Metric.ball c R) ((x n).point : ℂ) ≠
        connectedComponentIn (U ∩ Metric.ball c R) ((y n).point : ℂ)) :
    2 * R ≤ dist A B := by
  have hxc : Tendsto (fun n => dist (intrinsicDomainPosition U (x n)) c)
      atTop (nhds (dist c c)) := hx.dist tendsto_const_nhds
  have hyc : Tendsto (fun n => dist (intrinsicDomainPosition U (y n)) c)
      atTop (nhds (dist c c)) := hy.dist tendsto_const_nhds
  have hconst : Tendsto (fun _ : ℕ => 2 * R) atTop (nhds (2 * R)) := tendsto_const_nhds
  have hleft : Tendsto
      (fun n => 2 * R - dist (intrinsicDomainPosition U (x n)) c -
        dist (intrinsicDomainPosition U (y n)) c) atTop (nhds (2 * R)) := by
    simpa only [dist_self, sub_zero] using ((hconst.sub hxc).sub hyc)
  have hright : Tendsto
      (fun n => dist (intrinsicCompletionInclusion U (x n))
        (intrinsicCompletionInclusion U (y n))) atTop (nhds (dist A B)) := hA.dist hB
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [hlocal] with n hn
  have hfinite : intrinsicEDist U (x n).point (y n).point ≠ ⊤ :=
    (intrinsicEDist_lt_top (Fact.out : IsOpen U) (Fact.out : IsConnected U)
      (x n).point (y n).point).ne
  have hbound := intrinsicEDist_lower_of_local_components_ne U (x n).point (y n).point c R
    hn.1 hn.2.1 hn.2.2
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hfinite).mp hbound
  rw [← intrinsicDomain_dist_eq U (x n) (y n)] at hreal
  rw [(intrinsicCompletionInclusion_isometry U).dist_eq]
  exact hreal

/-- A positive-radius component barrier separates the two completion points. -/
theorem completion_ne_of_local_components_ne (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (x y : ℕ → IntrinsicDomain U) (A B : IntrinsicCompletion U) (c : ℂ) (R : ℝ)
    (hR : 0 < R)
    (hx : Filter.Tendsto (fun n => intrinsicDomainPosition U (x n)) Filter.atTop (nhds c))
    (hy : Filter.Tendsto (fun n => intrinsicDomainPosition U (y n)) Filter.atTop (nhds c))
    (hA : Filter.Tendsto (fun n => intrinsicCompletionInclusion U (x n)) Filter.atTop (nhds A))
    (hB : Filter.Tendsto (fun n => intrinsicCompletionInclusion U (y n)) Filter.atTop (nhds B))
    (hlocal : ∀ᶠ n in Filter.atTop,
      intrinsicDomainPosition U (x n) ∈ Metric.ball c R ∧
      intrinsicDomainPosition U (y n) ∈ Metric.ball c R ∧
      connectedComponentIn (U ∩ Metric.ball c R) ((x n).point : ℂ) ≠
        connectedComponentIn (U ∩ Metric.ball c R) ((y n).point : ℂ)) :
    A ≠ B := by
  have h := completion_dist_lower_of_local_components_ne U x y A B c R hx hy hA hB hlocal
  have hpos : 0 < dist A B := lt_of_lt_of_le (by linarith) h
  exact dist_pos.mp hpos

end Q32Legacy

#print axioms Q32Legacy.completion_dist_lower_of_local_components_ne
#print axioms Q32Legacy.completion_ne_of_local_components_ne
