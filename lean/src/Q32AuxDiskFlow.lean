import Q32AuxDiskDirection
import FourierParallelOrbitMetric

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The original good geodesics are locally straight in an oriented
auxiliary disk, with the actual direction quotient unchanged. -/
theorem auxDisk_locallyStraight (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (c : AuxFlatChart (RegularPart X sing)) (x : c.val.source) (θ : Direction)
    (hx : auxDirectionMk surface.regularFlat c x θ ∈ F.good) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      ∃ y : c.val.source, F.map t (auxDirectionMk surface.regularFlat c x θ) =
        auxDirectionMk surface.regularFlat c y θ ∧
        c.val y.val = c.val x.val + t • directionVector θ := by
  let e : DirectionChart (RegularPart X sing) :=
    ⟨chartAt Plane x.val, chart_mem_atlas _ _⟩
  have he : x.val ∈ e.val.source := mem_chart_source _ _
  let A := auxDiskMotion c e x.val x.property he
  obtain ⟨W,hW,hxW,hWs,hA⟩ := auxDiskMotion_spec c e x.val x.property he
  let U := c.val.source ∩ c.val ⁻¹' W
  have hU : IsOpen U := c.val.isOpen_inter_preimage hW
  have hxU : x.val ∈ U := ⟨x.property,hxW⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x.val hxU
  have hrep := auxDirectionMk_eq_old surface.regularFlat c x θ e he
  obtain ⟨τ,hτ,hflow⟩ := F.local_straight e x.val he (θ + A.angle) (hrep ▸ hx)
  refine ⟨min τ r, lt_min hτ hr, ?_⟩
  intro t ht
  obtain ⟨p,hpe,horb,hpe'⟩ := hflow t (ht.trans_le (min_le_left _ _))
  rw [← hrep] at horb
  have htravel := (regularFlow_phaseProj_lipschitz surface μ F
    (auxDirectionMk surface.regularFlat c x θ)).dist_le_mul t 0
  rw [F.zero, horb] at htravel
  have htravel' : dist p x.val ≤ |t| := by
    change dist p.val x.val.val ≤ |t|
    simpa [phaseProj, Real.dist_eq] using htravel
  have hpU : p ∈ U := hball (htravel'.trans_lt (ht.trans_le (min_le_right _ _)))
  let y : c.val.source := ⟨p,hpU.1⟩
  have hAy : auxDiskMotion c e p y.property hpe = A :=
    flatLocalMotion_eq_of_local (c.property e) _ _ hW hpU.2 hA
  have hyrep := auxDirectionMk_eq_old surface.regularFlat c y θ e hpe
  rw [hAy] at hyrep
  refine ⟨y, horb.trans hyrep.symm, ?_⟩
  apply A.isometry.injective
  have hbase := auxDiskMotion_apply c e p y.property hpe
  rw [hAy] at hbase
  change A.apply (c.val p) = _
  rw [hbase,hpe']
  have hdir : directionVector (θ + A.angle) =
      (A.rotation : ℂ) * directionVector θ := by
    simp only [directionVector, OrientedRigidMotion.rotation, Real.Angle.toCircle_add,
      Circle.coe_mul, mul_comm]
  have hzero : A.apply (c.val x.val) = e.val x.val :=
    auxDiskMotion_apply c e x.val x.property he
  rw [hdir, ← hzero]
  simp only [OrientedRigidMotion.apply, mul_add, mul_smul_comm]
  abel

/-- Extend the supplied straight germ to a full interval that stays in one
actual flat chart. The angle and spatial intercept are locally constant
there, and an interval is connected. -/
theorem auxDisk_straight_on_Icc
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (e : AuxFlatChart (RegularPart X sing))
    (q : RegularPhase surface) (hq : q ∈ F.good)
    (T : ℝ) (hT : 0 ≤ T)
    (hchart : ∀ t ∈ Icc (-T) T,
      directionProj surface.regularFlat (F.map t q) ∈ e.val.source) :
    ∀ t (ht : t ∈ Icc (-T) T),
      let z0 := auxDirectionEquiv surface.regularFlat e
        ⟨F.map 0 q, hchart 0 ⟨neg_nonpos.mpr hT, hT⟩⟩
      let zt := auxDirectionEquiv surface.regularFlat e ⟨F.map t q, hchart t ht⟩
      zt.2 = z0.2 ∧ e.val zt.1 = e.val z0.1 + t • directionVector z0.2 := by
  let I := Icc (-T) T
  let C (t : I) := auxDirectionEquiv surface.regularFlat e
    ⟨F.map t.val q, hchart t.val t.property⟩
  have hrep (t : I) : auxDirectionMk surface.regularFlat e (C t).1 (C t).2 = F.map t.val q :=
    congrArg Subtype.val ((auxDirectionEquiv surface.regularFlat e).symm_apply_apply
      ⟨F.map t.val q, hchart t.val t.property⟩)
  let A (t : I) : Plane × Direction :=
    (e.val (C t).1 - t.val • directionVector (C t).2, (C t).2)
  have hA : IsLocallyConstant A := by
    apply ((IsLocallyConstant.tfae A).out 1 0).mp
    intro u
    have hu : F.map u.val q ∈ F.good := (F.good_invariant u.val q).mp hq
    obtain ⟨ε, hε, hs⟩ := auxDisk_locallyStraight surface μ F e (C u).1 (C u).2
      ((hrep u).symm ▸ hu)
    have hm : ∀ᶠ v : I in 𝓝 u, |v.val - u.val| < ε := by
      have hv : Continuous (fun v : I => |v.val - u.val|) :=
        (continuous_subtype_val.sub continuous_const).abs
      exact hv.continuousAt.eventually_lt continuousAt_const (by simpa)
    filter_upwards [hm] with v hv
    obtain ⟨p, horb, hcoord⟩ := hs (v.val - u.val) hv
    rw [hrep u, ← F.add, sub_add_cancel] at horb
    have hx : C v = (p, (C u).2) := by
      unfold C
      have hsub : (⟨F.map v.val q, hchart v.val v.property⟩ :
          {z : RegularPhase surface // directionProj surface.regularFlat z ∈ e.val.source}) =
          auxDirectionMap surface.regularFlat e (p,(C u).2) :=
        Subtype.ext horb
      rw [hsub, auxDirectionEquiv_mk]
    dsimp only [A]
    rw [hx]
    congr 1
    change e.val p - v.val • directionVector (C u).2 =
      e.val (C u).1 - u.val • directionVector (C u).2
    rw [hcoord, sub_smul]
    abel
  letI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let o : I := ⟨0, ⟨neg_nonpos.mpr hT, hT⟩⟩
  intro t ht
  let v : I := ⟨t, ht⟩
  have hsame := hA.apply_eq_of_preconnectedSpace v o
  have hθ : (C v).2 = (C o).2 := congrArg (fun w : Plane × Direction => w.2) hsame
  have hx := congrArg (fun w : Plane × Direction => w.1) hsame
  change e.val (C v).1 - t • directionVector (C v).2 =
    e.val (C o).1 - (0 : ℝ) • directionVector (C o).2 at hx
  simp only [zero_smul, sub_zero, hθ] at hx
  exact ⟨hθ, sub_eq_iff_eq_add.mp hx⟩

#print axioms auxDisk_straight_on_Icc
#print axioms auxDisk_locallyStraight
end Q32.FlatSurface.FourierParallel
