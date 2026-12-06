import Q32ActualPartialFlow

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Topology
namespace Q32.FlatSurface

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_partialTransition (S : EuclideanConeSurface X sing) {t : ℝ}
    {z : RegularPhase S} (ht : z ∈ q32ActualPartialDomain S t) (s : ℝ) :
    (z ∈ q32ActualPartialDomain S (s+t) ↔
      q32ActualPartialMap S t z ∈ q32ActualPartialDomain S s) ∧
    (z ∈ q32ActualPartialDomain S (s+t) →
      q32ActualPartialMap S (s+t) z = q32ActualPartialMap S s (q32ActualPartialMap S t z)) := by
  have hrel := q32_maximalTrajectory_transition (q32_chartTrajectory_seed S.regularFlat) z t ht
  rw [q32ActualPartialMap_on S t z ht]
  refine ⟨hrel.1 s,fun hs => ?_⟩
  rw [q32ActualPartialMap_on S (s+t) z hs,
    q32ActualPartialMap_on S s _ ((hrel.1 s).mp hs)]
  exact hrel.2 s hs

theorem q32_partialInverse (S : EuclideanConeSurface X sing) {t : ℝ} {z : RegularPhase S}
    (ht : z ∈ q32ActualPartialDomain S t) :
    q32ActualPartialMap S t z ∈ q32ActualPartialDomain S (-t) ∧
      q32ActualPartialMap S (-t) (q32ActualPartialMap S t z) = z := by
  have hrel := q32_partialTransition S ht (-t)
  rw [neg_add_cancel] at hrel
  have h0 : z ∈ q32ActualPartialDomain S 0 := (q32SurfaceTrajectory S z).zero_I
  exact ⟨hrel.1.mp h0,(hrel.2 h0).symm.trans
    ((q32ActualPartialMap_on S 0 z h0).trans (q32SurfaceTrajectory S z).initial)⟩

theorem q32_partialImage_eq (S : EuclideanConeSurface X sing) (t : ℝ)
    {A : Set (RegularPhase S)} (hA : A ⊆ q32ActualPartialDomain S t) :
    q32ActualPartialMap S t '' A =
      q32ActualPartialDomain S (-t) ∩ q32ActualPartialMap S (-t) ⁻¹' A := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hd,he⟩ := q32_partialInverse S (hA hz)
    exact ⟨hd,by change q32ActualPartialMap S (-t) (q32ActualPartialMap S t z) ∈ A; rwa [he]⟩
  · rintro ⟨hd,hy⟩
    obtain ⟨_,he⟩ := q32_partialInverse S hd
    refine ⟨q32ActualPartialMap S (-t) y,hy,?_⟩
    simpa only [neg_neg] using he

theorem q32_partialSlice_measurable (S : EuclideanConeSurface X sing) (t : ℝ) :
    Measurable (q32ActualPartialMap S t) :=
  (q32ActualPartialMap_measurable S).comp (measurable_const.prodMk measurable_id)

theorem q32_partialSlice_continuousOn (S : EuclideanConeSurface X sing) (t : ℝ) :
    ContinuousOn (q32ActualPartialMap S t) (q32ActualPartialDomain S t) := by
  apply ContinuousOn.congr
    ((q32_actual_trajectory_open_continuous S.regularFlat).2.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun z => (t,z)) (q32ActualPartialDomain S t)
        (q32TrajectoryDomain (q32_chartTrajectory_seed S.regularFlat)) from fun _ hz => hz))
  intro z hz
  exact q32ActualPartialMap_on S t z hz

def Q32LocalVolume (S : EuclideanConeSurface X sing) (μ : FlatMeasures S.regularFlat)
    (t : ℝ) (z : RegularPhase S) : Prop :=
  ∃ U : Set (RegularPhase S), IsOpen U ∧ z ∈ U ∧ U ⊆ q32ActualPartialDomain S t ∧
    ∀ A : Set (RegularPhase S), MeasurableSet A → A ⊆ U →
      μ.liouville (q32ActualPartialMap S t '' A) = μ.liouville A

def Q32SmallTimeLocalVolume (S : EuclideanConeSurface X sing) (μ : FlatMeasures S.regularFlat) :
    Prop :=
  ∀ z : RegularPhase S, ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set (RegularPhase S),
    IsOpen V ∧ z ∈ V ∧ ∀ t, |t| < δ → ∀ y ∈ V, Q32LocalVolume S μ t y

theorem q32_localVolume_comp (S : EuclideanConeSurface X sing) (μ : FlatMeasures S.regularFlat)
    {s t : ℝ} {z : RegularPhase S} (ht : Q32LocalVolume S μ t z)
    (hs : Q32LocalVolume S μ s (q32ActualPartialMap S t z)) :
    Q32LocalVolume S μ (s+t) z := by
  obtain ⟨U,hU,hz,hUt,hvolU⟩ := ht
  obtain ⟨V,hV,hvz,hVs,hvolV⟩ := hs
  let H := U ∩ q32ActualPartialMap S t ⁻¹' V
  have hH : IsOpen H := by
    obtain ⟨W,hW,hweq⟩ := continuousOn_iff'.mp
      ((q32_partialSlice_continuousOn S t).mono hUt) V hV
    change IsOpen (U ∩ q32ActualPartialMap S t ⁻¹' V)
    rw [inter_comm,hweq]
    exact hW.inter hU
  have hHd : H ⊆ q32ActualPartialDomain S (s+t) :=
    fun _ hx => (q32_partialTransition S (hUt hx.1) s).1.mpr (hVs hx.2)
  refine ⟨H,hH,⟨hz,hvz⟩,hHd,?_⟩
  intro A hA hAH
  have htA : A ⊆ q32ActualPartialDomain S t := hAH.trans (inter_subset_left.trans hUt)
  have hAim : MeasurableSet (q32ActualPartialMap S t '' A) := by
    rw [q32_partialImage_eq S t htA]
    exact (q32ActualPartialDomain_open S (-t)).measurableSet.inter
      ((q32_partialSlice_measurable S (-t)) hA)
  have hAimV : q32ActualPartialMap S t '' A ⊆ V := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hAH hy).2
  have hcomp : q32ActualPartialMap S (s+t) '' A =
      q32ActualPartialMap S s '' (q32ActualPartialMap S t '' A) := by
    rw [← image_comp]
    exact image_congr (fun y hy => (q32_partialTransition S (htA hy) s).2 (hHd (hAH hy)))
  rw [hcomp,hvolV _ hAim hAimV,hvolU _ hA (hAH.trans inter_subset_left)]

theorem q32_localVolume_on_lifetime (S : EuclideanConeSurface X sing)
    (μ : FlatMeasures S.regularFlat) (hlocal : Q32SmallTimeLocalVolume S μ)
    {t : ℝ} {z : RegularPhase S} (ht : z ∈ q32ActualPartialDomain S t) :
    Q32LocalVolume S μ t z := by
  let T := q32SurfaceTrajectory S z
  let I := T.I
  let V (r : I) : Prop := Q32LocalVolume S μ r z
  letI : PreconnectedSpace I :=
    isPreconnected_iff_preconnectedSpace.mp T.interval.isPreconnected
  have hc : Continuous (fun r : I => T.path r) := T.continuous_path.restrict
  have hconst : IsLocallyConstant V := by
    apply ((IsLocallyConstant.tfae V).out 1 0).mp
    intro r
    obtain ⟨δ,hδ,W,hW,hrW,hs⟩ := hlocal (T.path r)
    have hnear : ∀ᶠ u : I in 𝓝 r, |u.val-r.val| < δ :=
      ((continuous_subtype_val.sub continuous_const).abs).continuousAt.eventually_lt
        continuousAt_const (by simpa)
    have hWnear : ∀ᶠ u : I in 𝓝 r, T.path u ∈ W :=
      hc.continuousAt.preimage_mem_nhds (hW.mem_nhds hrW)
    filter_upwards [hnear,hWnear] with u hu huW
    apply propext
    constructor
    · intro hsu
      have hδ' : |r.val-u.val| < δ := by rwa [abs_sub_comm]
      have h2 : Q32LocalVolume S μ (r.val-u.val) (q32ActualPartialMap S u.val z) := by
        rw [q32ActualPartialMap_on S u.val z u.property]
        exact hs _ hδ' _ huW
      simpa [V] using q32_localVolume_comp S μ hsu h2
    · intro hsr
      have h2 : Q32LocalVolume S μ (u.val-r.val) (q32ActualPartialMap S r.val z) := by
        rw [q32ActualPartialMap_on S r.val z r.property]
        exact hs _ hu _ hrW
      simpa [V] using q32_localVolume_comp S μ hsr h2
  let o : I := ⟨0,T.zero_I⟩
  have hzero : V o := by
    obtain ⟨δ,hδ,W,hW,hz,hs⟩ := hlocal z
    exact hs 0 (by simpa) z hz
  exact (hconst.apply_eq_of_preconnectedSpace (⟨t,ht⟩ : I) o).mpr hzero

theorem q32_restrictedLiouville_of_small_local_volume (S : EuclideanConeSurface X sing)
    (μ : FlatMeasures S.regularFlat) (hlocal : Q32SmallTimeLocalVolume S μ) :
    Q32ActualRestrictedLiouville S μ := by
  classical
  intro t
  letI : SecondCountableTopology (RegularPhase S) :=
    FourierParallel.regularPhase_secondCountable S
  let D := q32ActualPartialDomain S (-t)
  let Dplus := q32ActualPartialDomain S t
  let ν := Measure.map (q32ActualPartialMap S t) (μ.liouville.restrict Dplus)
  have ht (z : D) := q32_localVolume_on_lifetime S μ hlocal z.property
  choose U hU hsubs hsub hvol using ht
  have hcover : (⋃ z : D, U z) = D := by
    apply Subset.antisymm (iUnion_subset hsub)
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hsubs ⟨x,hx⟩⟩
  have hν : ν.restrict D = ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply (ae_map_iff (μ := μ.liouville.restrict Dplus)
      (q32_partialSlice_measurable S t).aemeasurable
      (q32ActualPartialDomain_open S (-t)).measurableSet).2
    filter_upwards [ae_restrict_mem (q32ActualPartialDomain_open S t).measurableSet]
      with z hz using (q32_partialInverse S hz).1
  have hrestrict (z : D) : ν.restrict (U z) = μ.liouville.restrict (U z) := by
    ext A hA
    rw [Measure.restrict_apply hA,Measure.restrict_apply hA]
    let B := A ∩ U z
    have hBmeas : MeasurableSet B := hA.inter (hU z).measurableSet
    have hBD : B ⊆ D := inter_subset_right.trans (hsub z)
    change ν B = μ.liouville B
    change Measure.map (q32ActualPartialMap S t) (μ.liouville.restrict Dplus) B = _
    rw [Measure.map_apply (q32_partialSlice_measurable S t) hBmeas,
      Measure.restrict_apply ((q32_partialSlice_measurable S t) hBmeas),inter_comm]
    have himg := q32_partialImage_eq S (-t) hBD
    rw [neg_neg] at himg
    rw [← himg]
    exact hvol z B hBmeas inter_subset_right
  obtain ⟨J,hJ,hJcov⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  have hgroup := (Measure.restrict_biUnion_congr (t := U) hJ).2 (fun i _ => hrestrict i)
  rw [hJcov,hcover,hν] at hgroup
  exact hgroup

#print axioms q32_partialImage_eq
#print axioms q32_localVolume_on_lifetime
#print axioms q32_restrictedLiouville_of_small_local_volume
end Q32.FlatSurface
