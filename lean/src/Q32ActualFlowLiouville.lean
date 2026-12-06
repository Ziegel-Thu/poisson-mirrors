import Q32ActualContinuation
import Q32ChartTranslationMeasure
import Q32LocalMeasurePropagation

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Topology
namespace Q32.FlatSurface
open FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_actual_chartTranslate (S : EuclideanConeSurface X sing)
    (e : DirectionChart (RegularPart X sing)) {p₀ : RegularPart X sing} {δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball (e.val p₀) (2*δ) ⊆ e.val.target)
    {t : ℝ} (ht : |t| < δ) (q : phaseOldDom S.regularFlat e)
    (hq : e.val (directionProj S.regularFlat q.val) ∈ Metric.ball (e.val p₀) δ) :
    ∃ hd : q.val ∈ q32ActualPartialDomain S t,
      ∃ hq' : q32ActualPartialMap S t q.val ∈ phaseOldDom S.regularFlat e,
        oldPhaseCoord S.regularFlat e ⟨q32ActualPartialMap S t q.val,hq'⟩ =
          straightStep t (oldPhaseCoord S.regularFlat e q) := by
  let c := directionLocalEquiv S.regularFlat e q
  have hc : directionMk S.regularFlat e c.1 c.1.property c.2 = q.val :=
    congrArg Subtype.val ((directionLocalEquiv S.regularFlat e).symm_apply_apply q)
  have hcb : (c.1 : RegularPart X sing) = directionProj S.regularFlat q.val :=
    directionLocalEquiv_base S.regularFlat e q
  have hcBall : e.val c.1 ∈ Metric.ball (e.val p₀) δ := hcb.symm ▸ hq
  have hcoords (r : ℝ) (hr : r ∈ Ioo (-δ) δ) :
      e.val c.1 + r • directionVector c.2 ∈ e.val.target := by
    apply hball
    apply Metric.mem_ball.mpr
    have hbase := Metric.mem_ball.mp hcBall
    have hr' := abs_lt.mpr hr
    have hd : dist (e.val c.1 + r • directionVector c.2) (e.val c.1) = |r| := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_directionVector,mul_one,Real.norm_eq_abs]
    linarith [dist_triangle (e.val c.1 + r • directionVector c.2) (e.val c.1) (e.val p₀)]
  have htI := abs_lt.mp ht
  have ⟨hinc,hline⟩ := q32_trajectory_chartInterval S e c.1 c.1.property c.2 isOpen_Ioo
    ordConnected_Ioo ⟨neg_lt_zero.mpr hδ,hδ⟩ hcoords
  have htD : q.val ∈ q32ActualPartialDomain S t := hc ▸ hinc htI
  let w := e.val c.1 + t • directionVector c.2
  let y := e.val.symm w
  let hy : y ∈ e.val.source := e.val.map_target (hcoords t htI)
  have hm : q32ActualPartialMap S t q.val = directionMk S.regularFlat e y hy c.2 := by
    rw [q32ActualPartialMap_on S t q.val htD,← hc]
    exact (hline htI).symm.trans (dif_pos (hcoords t htI))
  have hmDom : q32ActualPartialMap S t q.val ∈ phaseOldDom S.regularFlat e := by
    rw [hm]
    simpa only [phaseOldDom,mem_setOf_eq,directionProj_mk] using hy
  refine ⟨htD,hmDom,?_⟩
  unfold oldPhaseCoord
  have hsub : (⟨q32ActualPartialMap S t q.val,hmDom⟩ : phaseOldDom S.regularFlat e) =
      ⟨directionMk S.regularFlat e y hy c.2,by simpa only [phaseOldDom,mem_setOf_eq,directionProj_mk] using hy⟩ :=
    Subtype.ext hm
  rw [hsub]
  refine (congrArg (parallelChartProductMap e) (directionLocalEquiv_mk S.regularFlat e y hy c.2)).trans ?_
  change (e.val y,c.2) = (e.val c.1 + t • directionVector c.2,c.2)
  rw [e.val.right_inv (hcoords t htI)]

/-- Basic time-local volume law, in actual volume × Haar coordinates. -/
theorem q32_actual_small_local_volume (S : EuclideanConeSurface X sing)
    (μ : FlatMeasures S.regularFlat) : Q32SmallTimeLocalVolume S μ := by
  letI : ProperSpace X := S.proper
  intro z
  let p₀ := directionProj S.regularFlat z
  let e : DirectionChart (RegularPart X sing) := ⟨chartAt Plane p₀,chart_mem_atlas _ _⟩
  have hp₀ : p₀ ∈ e.val.source := mem_chart_source _ _
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp e.val.open_target _ (e.val.map_source hp₀)
  let δ := R/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have h2δ : Metric.ball (e.val p₀) (2*δ) ⊆ e.val.target := by
    simpa [show 2*δ = R by dsimp [δ]; ring] using hball
  let V := directionProj S.regularFlat ⁻¹' (e.val.source ∩ e.val ⁻¹' Metric.ball (e.val p₀) δ)
  have hV : IsOpen V :=
    (e.val.isOpen_inter_preimage Metric.isOpen_ball).preimage (directionProj_continuous S.regularFlat)
  have hzV : z ∈ V := ⟨hp₀,Metric.mem_ball_self hδ⟩
  refine ⟨δ,hδ,V,hV,hzV,?_⟩
  intro t ht q hq
  have htrans (x : RegularPhase S) (hx : x ∈ V) := q32_actual_chartTranslate S e
    hδ h2δ ht (⟨x,hx.1⟩ : phaseOldDom S.regularFlat e) hx.2
  refine ⟨V,hV,hq,fun x hx => by obtain ⟨hd,_,_⟩ := htrans x hx; exact hd,?_⟩
  intro A _ hA
  have hAD : A ⊆ phaseOldDom S.regularFlat e := fun x hx => (hA hx).1
  have hAiD : q32ActualPartialMap S t '' A ⊆ phaseOldDom S.regularFlat e := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨_,hd,_⟩ := htrans x (hA hx)
    exact hd
  have hset : q32_chartCoordImage S.regularFlat e (q32ActualPartialMap S t '' A) =
      straightStep t '' q32_chartCoordImage S.regularFlat e A := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨x,hx,hxu⟩ := (show u.val ∈ q32ActualPartialMap S t '' A from hu)
      obtain ⟨_,hd,hformula⟩ := htrans x (hA hx)
      have hqeq : (⟨q32ActualPartialMap S t x,hd⟩ : phaseOldDom S.regularFlat e) = u :=
        Subtype.ext hxu
      refine ⟨oldPhaseCoord S.regularFlat e ⟨x,(hA hx).1⟩,⟨⟨x,(hA hx).1⟩,hx,rfl⟩,?_⟩
      exact hformula.symm.trans (congrArg (oldPhaseCoord S.regularFlat e) hqeq)
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      obtain ⟨_,hd,hformula⟩ := htrans x (hA hx)
      exact ⟨⟨q32ActualPartialMap S t x,hd⟩,⟨x,hx,rfl⟩,hformula⟩
  rw [← q32_chartCoordImage_measure S.regularFlat μ e hAiD,
    ← q32_chartCoordImage_measure S.regularFlat μ e hAD,hset,q32_straightStep_measure_image]

theorem q32_actual_restrictedLiouville (S : EuclideanConeSurface X sing)
    (μ : FlatMeasures S.regularFlat) : Q32ActualRestrictedLiouville S μ :=
  q32_restrictedLiouville_of_small_local_volume S μ (q32_actual_small_local_volume S μ)

theorem q32_construct_regularGeodesicFlow (S : EuclideanConeSurface X sing)
    (μ : FlatMeasures S.regularFlat) : Nonempty (RegularGeodesicFlow S μ) :=
  q32_actualRegularGeodesicFlow_of_restrictedLiouville S μ (q32_actual_restrictedLiouville S μ)

#print axioms q32_actual_chartTranslate
#print axioms q32_actual_small_local_volume
#print axioms q32_actual_restrictedLiouville
#print axioms q32_construct_regularGeodesicFlow
end Q32.FlatSurface
