import Q32ConeFailureMesh

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Q32.FlatSurface

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The unfinished continuation obligation has no measure-theoretic content.
A maximal partial trajectory lasts to a positive cutoff and its unit-speed
base path can only fail to extend if its limit is singular. -/
def Q32PartialContinuation (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : Q32PartialConeFlow surface μ) : Prop :=
  ∀ t z, z ∉ F.domain t →
    ∃ a : ℝ, 0 < a ∧ a ≤ |t| ∧
      (∀ r ∈ Ico 0 a, z ∈ F.domain (if 0 ≤ t then r else -r)) ∧
      let γ := fun r : ℝ => phaseProj surface (F.map (if 0 ≤ t then r else -r) z)
      LipschitzOnWith 1 γ (Ico 0 a) ∧
        ∀ p, Tendsto γ (𝓝[Ico 0 a] a) (𝓝 p) → p ∈ sing

theorem q32_limit_of_unit_speed_halfOpen [CompleteSpace X] {a : ℝ} (ha : 0 < a)
    {γ : ℝ → X} (hγ : LipschitzOnWith 1 γ (Ico 0 a)) :
    ∃ p, Tendsto γ (𝓝[Ico 0 a] a) (𝓝 p) ∧
      ∀ r ∈ Ico 0 a, dist (γ r) p ≤ a-r := by
  haveI : (𝓝[Ico (0:ℝ) a] a).NeBot := right_nhdsWithin_Ico_neBot ha
  have hc : Cauchy (𝓝[Ico (0:ℝ) a] a) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).cauchy_map
  obtain ⟨p,hp⟩ := cauchy_map_iff_exists_tendsto.mp
    (hc.map_of_le hγ.uniformContinuousOn (show 𝓝[Ico (0:ℝ) a] a ≤ 𝓟 (Ico 0 a) from inf_le_right))
  refine ⟨p,hp,?_⟩
  intro r hr
  have h1 : Tendsto (fun s => dist (γ r) (γ s)) (𝓝[Ico 0 a] a) (𝓝 (dist (γ r) p)) :=
    tendsto_const_nhds.dist hp
  have h2 : Tendsto (fun s : ℝ => s-r) (𝓝[Ico 0 a] a) (𝓝 (a-r)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
  apply le_of_tendsto_of_tendsto h1 h2
  have hb : ∀ᶠ s : ℝ in 𝓝[Ico 0 a] a, r < s :=
    (lt_mem_nhds hr.2).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hb] with s hs hrs
  simpa [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hrs.le),neg_sub] using hγ.dist_le_mul r hr s hs

theorem q32_partialConeEndpoint_of_continuation (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : Q32PartialConeFlow surface μ)
    (h : Q32PartialContinuation surface μ F) : Q32PartialConeEndpoint surface μ F := by
  letI : ProperSpace X := surface.proper
  intro t z hz
  obtain ⟨a,ha,ht,hdom,hγ,hmax⟩ := h t z hz
  obtain ⟨p,hp,hdist⟩ := q32_limit_of_unit_speed_halfOpen ha hγ
  exact ⟨a,p,ha,ht,hmax p hp,fun r hr => ⟨hdom r hr, hdist r hr⟩⟩

theorem q32_regularGeodesicFlow_of_continuation (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : Q32PartialConeFlow surface μ)
    (h : Q32PartialContinuation surface μ F) : Nonempty (RegularGeodesicFlow surface μ) :=
  q32_regularGeodesicFlow_of_partial surface μ F
    (q32_partialTerminationMesh_of_endpoint surface μ F
      (q32_partialConeEndpoint_of_continuation surface μ F h))

#print axioms q32_limit_of_unit_speed_halfOpen
#print axioms q32_partialConeEndpoint_of_continuation
#print axioms q32_regularGeodesicFlow_of_continuation
end Q32.FlatSurface
