import FourierParallelGoodAverage
import Q32FiniteDoubleFrontier

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Q32.FlatSurface

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Regular local trajectories up to their genuine maximal lifetime.
Reversibility and volume conservation are stated only on the partial
domain; no conullity is assumed. -/
structure Q32PartialConeFlow (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) where
  domain : ℝ → Set (RegularPhase surface)
  map : ℝ → RegularPhase surface → RegularPhase surface
  domain_measurable : ∀ t, MeasurableSet (domain t)
  map_measurable : Measurable (Function.uncurry map)
  domain_zero : domain 0 = univ
  map_zero : ∀ z, map 0 z = z
  domain_interval : ∀ s t, s ∈ uIcc 0 t → domain t ⊆ domain s
  domain_comp : ∀ s t z, z ∈ domain t →
    (z ∈ domain (s+t) ↔ map t z ∈ domain s)
  map_comp : ∀ s t z, z ∈ domain t → z ∈ domain (s+t) →
    map (s+t) z = map s (map t z)
  map_measure : ∀ t, Measure.map (map t) (μ.liouville.restrict (domain t)) =
    μ.liouville.restrict (domain (-t))
  local_straight : LocallyStraight surface {z | ∀ t, z ∈ domain t} map

def q32ConeNeighborhood (surface : EuclideanConeSurface X sing) (δ : ℝ) :
    Set (RegularPhase surface) :=
  {q | ∃ p ∈ sing, dist (phaseProj surface q) p < δ}

def Q32PartialTerminationMesh (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : Q32PartialConeFlow surface μ) : Prop :=
  ∀ (t : ℝ) (δ : ℝ), 0 < δ →
    ∃ K : Finset ℝ, (K.card : ℝ) ≤ 2 * (|t| / δ)+2 ∧
      (F.domain t)ᶜ ⊆ ⋃ r ∈ K, F.domain r ∩ F.map r ⁻¹' q32ConeNeighborhood surface δ

private theorem q32_coneNeighborhood_measurable (surface : EuclideanConeSurface X sing)
    (δ : ℝ) : MeasurableSet (q32ConeNeighborhood surface δ) := by
  letI : ProperSpace X := surface.proper
  have heq : q32ConeNeighborhood surface δ =
      phaseProj surface ⁻¹' (⋃ p ∈ sing, Metric.ball p δ) := by
    ext q
    simp [q32ConeNeighborhood,Metric.mem_ball]
  rw [heq]
  exact (isOpen_biUnion (fun _ _ => Metric.isOpen_ball)).measurableSet.preimage
    (measurable_subtype_coe.comp (directionProj_measurable surface.regularFlat))

private theorem q32_partial_probe_mass (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : Q32PartialConeFlow surface μ)
    (r δ : ℝ) : μ.liouville (F.domain r ∩ F.map r ⁻¹' q32ConeNeighborhood surface δ) ≤
      μ.liouville (q32ConeNeighborhood surface δ) := by
  have hN := q32_coneNeighborhood_measurable surface δ
  have hmap : Measurable (F.map r) := F.map_measurable.comp (measurable_const.prodMk measurable_id)
  calc
    _ = (μ.liouville.restrict (F.domain r)) (F.map r ⁻¹' q32ConeNeighborhood surface δ) := by
      rw [Measure.restrict_apply (hmap hN),inter_comm]
    _ = (μ.liouville.restrict (F.domain (-r))) (q32ConeNeighborhood surface δ) := by
      rw [← F.map_measure r,Measure.map_apply hmap hN]
    _ ≤ _ := Measure.restrict_le_self _

theorem q32_partial_domain_conull (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : Q32PartialConeFlow surface μ)
    (hmesh : Q32PartialTerminationMesh surface μ F) (t : ℝ) :
    μ.liouville (F.domain t)ᶜ = 0 := by
  classical
  have hbnd (δ : ℝ) (hδ : 0 < δ) (C : ℝ) (hC : 0 ≤ C)
      (hN : μ.liouville (q32ConeNeighborhood surface δ) ≤ ENNReal.ofReal (C*δ^2)) :
      μ.liouville (F.domain t)ᶜ ≤ ENNReal.ofReal (C*(2 * |t| * δ+2*δ^2)) := by
    obtain ⟨K,hK,hcover⟩ := hmesh t δ hδ
    calc
      _ ≤ μ.liouville (⋃ r ∈ K, F.domain r ∩ F.map r ⁻¹' q32ConeNeighborhood surface δ) :=
        measure_mono hcover
      _ ≤ ∑ r ∈ K, μ.liouville (F.domain r ∩ F.map r ⁻¹' q32ConeNeighborhood surface δ) :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ r ∈ K, ENNReal.ofReal (C*δ^2) :=
        Finset.sum_le_sum fun r _ => (q32_partial_probe_mass surface μ F r δ).trans hN
      _ = (K.card : ℝ≥0∞) * ENNReal.ofReal (C*δ^2) := by simp [nsmul_eq_mul]
      _ = ENNReal.ofReal ((K.card : ℝ)*(C*δ^2)) := by
        rw [ENNReal.ofReal_mul (p := (K.card : ℝ)) (by positivity), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have hh := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ C*δ^2)
        have heq : (2 * (|t| / δ)+2)*(C*δ^2) = C*(2 * |t| * δ+2*δ^2) := by field_simp [hδ.ne'] <;> ring
        linarith)
  by_cases hsing : sing.Nonempty
  · obtain ⟨C,hC,harea⟩ := FourierParallel.coneClearance_liouville_quadratic surface μ hsing
    have hsub (δ : ℝ) : q32ConeNeighborhood surface δ ⊆
        {z | FourierParallel.coneClearance surface z ≤ δ} := by
      rintro z ⟨p,hp,hd⟩
      exact (Metric.infDist_le_dist_of_mem (show p ∈ (↑sing : Set X) from hp)).trans hd.le
    have hδ : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧
        ∀ p : {x : X // x ∈ sing}, δ < (surface.cone p).radius := by
      have hp : ∀ᶠ δ : ℝ in 𝓝 0, ∀ p : {x : X // x ∈ sing}, δ < (surface.cone p).radius :=
        eventually_all.mpr fun p => continuous_id.continuousAt.eventually_lt
          continuousAt_const (surface.cone p).radius_pos
      exact (show ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
        (hp.filter_mono nhdsWithin_le_nhds)
    have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal (C*(2 * |t| * δ+2*δ^2))) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ => C*(2 * |t| * δ+2*δ^2)) := by fun_prop
      have hh := (ENNReal.continuous_ofReal.comp hc).continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)
      simpa [ContinuousWithinAt,Function.comp_def] using hh
    exact le_antisymm
      (ge_of_tendsto hlim (hδ.mono fun δ hd => hbnd δ hd.1 C hC ((measure_mono (hsub δ)).trans
        (harea δ hd.1 hd.2)))) bot_le
  · have hN : q32ConeNeighborhood surface 1 = ∅ := by
      ext q
      simp [q32ConeNeighborhood,show sing = ∅ from Finset.not_nonempty_iff_eq_empty.mp hsing]
    exact le_antisymm (by simpa using hbnd 1 one_pos 0 le_rfl (by rw [hN]; simp)) bot_le

theorem q32_regularGeodesicFlow_of_partial_spec (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : Q32PartialConeFlow surface μ)
    (hmesh : Q32PartialTerminationMesh surface μ F) :
    ∃ A : RegularGeodesicFlow surface μ,
      (∀ z, z ∈ A.good ↔ ∀ t, z ∈ F.domain t) ∧
      ∀ t z, z ∈ A.good → A.map t z = F.map t z := by
  classical
  let G := ⋂ n : ℕ, F.domain (n:ℝ) ∩ F.domain (-(n:ℝ))
  have hG : MeasurableSet G := MeasurableSet.iInter fun n =>
    (F.domain_measurable _).inter (F.domain_measurable _)
  have hfull : ∀ z, z ∈ G ↔ ∀ t, z ∈ F.domain t := by
    intro z
    constructor
    · intro hz t
      obtain ⟨n,hn⟩ := exists_nat_ge |t|
      have hh := mem_iInter.mp hz n
      by_cases ht : 0 ≤ t
      · exact F.domain_interval t (n:ℝ) (by rw [uIcc_of_le (by positivity)]; exact
          ⟨ht, (le_abs_self t).trans hn⟩) hh.1
      · exact F.domain_interval t (-(n:ℝ)) (by rw [uIcc_of_ge (neg_nonpos.mpr (Nat.cast_nonneg _))]; exact
          ⟨by linarith [neg_abs_le t],le_of_not_ge ht⟩) hh.2
    · intro h
      exact mem_iInter.mpr fun n => ⟨h _,h _⟩
  have hg : ∀ᵐ z ∂μ.liouville, z ∈ G := by
    have hn (n : ℕ) : ∀ᵐ z ∂μ.liouville, z ∈ F.domain (n:ℝ) ∩ F.domain (-(n:ℝ)) := by
      have h1 : ∀ᵐ z ∂μ.liouville, z ∈ F.domain (n:ℝ) := q32_partial_domain_conull surface μ F hmesh _
      have h2 : ∀ᵐ z ∂μ.liouville, z ∈ F.domain (-(n:ℝ)) := q32_partial_domain_conull surface μ F hmesh _
      exact h1.and h2
    simpa only [G,mem_iInter] using (ae_all_iff.mpr hn)
  let T (t : ℝ) (z : RegularPhase surface) := if z ∈ G then F.map t z else z
  have hpres (t : ℝ) : MeasurePreserving (T t) μ.liouville μ.liouville := by
    have hmap : Measurable (F.map t) := F.map_measurable.comp (measurable_const.prodMk measurable_id)
    refine ⟨hmap.piecewise hG measurable_id,?_⟩
    have hz (d : ℝ) : μ.liouville.restrict (F.domain d) = μ.liouville :=
      Measure.restrict_eq_self_of_ae_mem (q32_partial_domain_conull surface μ F hmesh _)
    have he : (T t) =ᵐ[μ.liouville] F.map t := hg.mono fun _ h => if_pos h
    calc
      Measure.map (T t) μ.liouville = Measure.map (F.map t) μ.liouville := Measure.map_congr he
      _ = Measure.map (F.map t) (μ.liouville.restrict (F.domain t)) :=
        congrArg (Measure.map (F.map t)) (hz t).symm
      _ = μ.liouville.restrict (F.domain (-t)) := F.map_measure t
      _ = μ.liouville := hz (-t)
  have hginv (t : ℝ) {z : RegularPhase surface} (hz : z ∈ G) : F.map t z ∈ G :=
    (hfull _).mpr fun s => (F.domain_comp s t z ((hfull z).mp hz t)).mp ((hfull z).mp hz (s+t))
  refine ⟨{
    good := G, good_measurable := hG, good_conull := hg
    map := T, measurable := F.map_measurable.piecewise (measurable_snd hG) measurable_snd
    zero := ?_, add := ?_, good_invariant := ?_, bad_fixed := fun _ _ hz => if_neg hz
    preserving := hpres, local_straight := ?_ },?_,?_⟩
  · intro z
    by_cases hz : z ∈ G <;> simp [T,hz,F.map_zero]
  · intro s t z
    by_cases hz : z ∈ G
    · simp only [T,if_pos hz,if_pos (hginv t hz)]
      exact F.map_comp s t z ((hfull z).mp hz t) ((hfull z).mp hz (s+t))
    · simp [T,hz]
  · intro t z
    by_cases hz : z ∈ G
    · exact ⟨fun _ => by simpa [T,hz] using hginv t hz,fun _ => hz⟩
    · simp [T,hz]
  · intro e p hp θ hg'
    obtain ⟨ε,hε,hh⟩ := F.local_straight e p hp θ ((hfull _).mp hg')
    exact ⟨ε,hε,fun t ht => by simpa only [T,if_pos hg'] using hh t ht⟩

  · exact hfull
  · intro t z hz
    exact if_pos hz

theorem q32_regularGeodesicFlow_of_partial (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : Q32PartialConeFlow surface μ)
    (hmesh : Q32PartialTerminationMesh surface μ F) : Nonempty (RegularGeodesicFlow surface μ) :=
  ⟨(q32_regularGeodesicFlow_of_partial_spec surface μ F hmesh).choose⟩

#print axioms q32_regularGeodesicFlow_of_partial_spec
#print axioms q32_partial_domain_conull
#print axioms q32_regularGeodesicFlow_of_partial
end Q32.FlatSurface
