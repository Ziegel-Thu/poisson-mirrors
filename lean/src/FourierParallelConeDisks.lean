import FourierParallelClearance
import FoundationConeSafeDisks

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Reuse the previous cone metric construction, on the definitionally
identical polar quotient appearing in the production surface. -/
private theorem legacy_dist_eq {a : ℝ} [Fact (0 < a)] (x y : Q32Legacy.ConeRaw a) :
    dist x y = coneRawDist (show ConeRaw a from x) (show ConeRaw a from y) := by
  rw [Q32Legacy.coneRaw_dist_eq]
  rfl

private theorem legacy_dist_vertex {a : ℝ} [Fact (0 < a)] (q : Q32Legacy.ConeRaw a) :
    dist q (Q32Legacy.coneRawVertex a) = (coneRawRadius (show ConeRaw a from q) : ℝ) := by
  rw [Q32Legacy.coneRaw_dist_eq]
  exact coneMassRawDist_vertex (show ConeRaw a from q)

/-- The supplied cone model restricts to a completed metric ball around any
of its interior points, with no change to either metric. -/
private theorem actualConeBall_restrict (p : {z : X // z ∈ sing})
    (N : ConeBall X sing p) (x : X)
    (hx : x ∈ Metric.ball p.val N.radius) (ρ : ℝ)
    (hmargin : dist x p.val + ρ ≤ N.radius) :
    letI : Fact (0 < N.angle) := ⟨N.angle_pos⟩
    Nonempty (↥(Metric.ball x ρ) ≃ᵢ
      ↥(Metric.ball (show Q32Legacy.ConeRaw N.angle from (N.model ⟨x,hx⟩).val) ρ)) := by
  letI : Fact (0 < N.angle) := ⟨N.angle_pos⟩
  let m : Q32Legacy.ConeRaw N.angle := (N.model ⟨x,hx⟩).val
  have hsrc : Metric.ball x ρ ⊆ Metric.ball p.val N.radius := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    linarith [dist_triangle y x p.val]
  have hm : dist m (Q32Legacy.coneRawVertex N.angle) = dist x p.val := by
    rw [legacy_dist_vertex]
    exact coneBall_model_radius N ⟨x,hx⟩
  have htarget (v : Metric.ball m ρ) : (coneRawRadius v.val : ℝ) < N.radius := by
    have hv : dist v.val m < ρ := v.property
    have htri := dist_triangle v.val m (Q32Legacy.coneRawVertex N.angle)
    rw [hm, legacy_dist_vertex] at htri
    linarith
  have hfor (u : Metric.ball x ρ) :
      (show Q32Legacy.ConeRaw N.angle from (N.model ⟨u.val,hsrc u.property⟩).val) ∈
        Metric.ball m ρ := by
    rw [Metric.mem_ball, legacy_dist_eq]
    exact (N.dist_eq ⟨u.val, hsrc u.property⟩ ⟨x,hx⟩).symm ▸ u.property
  have hback (v : Metric.ball m ρ) :
      (N.model.symm ⟨v.val, htarget v⟩).val ∈ Metric.ball x ρ := by
    rw [Metric.mem_ball]
    have hd := N.dist_eq (N.model.symm ⟨v.val, htarget v⟩) ⟨x,hx⟩
    rw [N.model.apply_symm_apply, ← legacy_dist_eq] at hd
    exact hd.trans_lt v.property
  refine ⟨{
    toFun := fun u => ⟨(N.model ⟨u.val,hsrc u.property⟩).val, hfor u⟩
    invFun := fun v => ⟨(N.model.symm ⟨v.val,htarget v⟩).val, hback v⟩
    left_inv := fun u => Subtype.ext (congrArg (fun w : Metric.ball p.val N.radius => w.val)
      (N.model.left_inv ⟨u.val,hsrc u.property⟩))
    right_inv := fun v => Subtype.ext (congrArg
      (fun w : {q : ConeRaw N.angle // (coneRawRadius q : ℝ) < N.radius} => w.val)
      (N.model.right_inv ⟨v.val,htarget v⟩))
    isometry_toFun := Isometry.of_dist_eq ?_ }⟩
  intro u v
  change dist (show Q32Legacy.ConeRaw N.angle from (N.model ⟨u.val,hsrc u.property⟩).val)
    (show Q32Legacy.ConeRaw N.angle from (N.model ⟨v.val,hsrc v.property⟩).val) = dist u.val v.val
  rw [legacy_dist_eq]
  exact (N.dist_eq ⟨u.val,hsrc u.property⟩ ⟨v.val,hsrc v.property⟩).symm

/-- The true metric surface has flat disks of radius a fixed proportion of
distance to each cone, in the inner half of its cone chart. No smoothability
or orientation of the ambient metric disk is assumed in this metric result. -/
theorem cone_nearby_metricFlatDisks (surface : EuclideanConeSurface X sing)
    (p : {z : X // z ∈ sing}) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x : X,
      0 < dist x p.val → dist x p.val < (surface.cone p).radius / 2 →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ c * dist x p.val →
      (∀ y ∈ Metric.ball x ρ, y ∉ sing) ∧
      Nonempty (↥(Metric.ball x ρ) ≃ᵢ ↥(Metric.ball (0 : Plane) ρ)) := by
  let N := surface.cone p
  letI : Fact (0 < N.angle) := ⟨N.angle_pos⟩
  obtain ⟨c, hc, hc1, hflat⟩ := Q32Legacy.coneSafeDisks N.angle
  refine ⟨c, hc, hc1, ?_⟩
  intro x hxp hsmall ρ hρ hρc
  have hx : x ∈ Metric.ball p.val N.radius := by
    exact Metric.mem_ball.mpr (hsmall.trans (half_lt_self N.radius_pos))
  have hρx : ρ < dist x p.val := hρc.trans_lt (by nlinarith)
  have hmargin : dist x p.val + ρ ≤ N.radius := by linarith
  have havoids : ∀ y ∈ Metric.ball x ρ, y ∉ sing := by
    intro y hy hys
    have hy' : y ∈ Metric.ball p.val N.radius := by
      rw [Metric.mem_ball] at hy ⊢
      linarith [dist_triangle y x p.val]
    have hycenter := (N.isolated y hy').mp hys
    subst y
    rw [Metric.mem_ball, dist_comm] at hy
    linarith
  let m : Q32Legacy.ConeRaw N.angle := (N.model ⟨x,hx⟩).val
  have hm : (Q32Legacy.coneRawRadius m : ℝ) = dist x p.val :=
    coneBall_model_radius N ⟨x,hx⟩
  have hm0 : m ≠ Q32Legacy.coneRawVertex N.angle := by
    intro he
    have hrad := (Q32Legacy.coneRawRadius_eq_zero_iff m).mpr he
    rw [show Q32Legacy.coneRawRadius m = 0 from hrad, NNReal.coe_zero] at hm
    linarith
  have hleg := hflat m hm0
  have hrho : dist m m + ρ ≤ c * (Q32Legacy.coneRawRadius m : ℝ) := by
    simpa only [dist_self, zero_add, hm] using hρc
  obtain ⟨_, _, _, _, _, _, _, _, E, _⟩ := hleg.recenter m ρ hρ hrho
  obtain ⟨D⟩ := actualConeBall_restrict p N x hx ρ hmargin
  exact ⟨havoids, ⟨D.trans E⟩⟩

/-- A single angular constant works simultaneously near all cone tips. -/
theorem cone_nearby_safe_scale (surface : EuclideanConeSurface X sing)
    (hsing : sing.Nonempty) :
    ∃ A : ℝ, 0 < A ∧ ∀ p : {z : X // z ∈ sing}, ∀ x : X, ∀ δ > 0,
      A * δ < Metric.infDist x (↑sing : Set X) →
      dist x p.val < (surface.cone p).radius / 2 →
      (∀ y ∈ Metric.ball x (4 * δ), y ∉ sing) ∧
      Nonempty (↥(Metric.ball x (4 * δ)) ≃ᵢ ↥(Metric.ball (0 : Plane) (4 * δ))) := by
  classical
  let I := {z : X // z ∈ sing}
  letI : Nonempty I := by
    obtain ⟨a, ha⟩ := hsing
    exact ⟨⟨a, ha⟩⟩
  choose c hc hc' hm using cone_nearby_metricFlatDisks surface
  let hI : (Finset.univ : Finset I).Nonempty := Finset.univ_nonempty
  let c₀ := (Finset.univ : Finset I).inf' hI c
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff hI).mpr (fun p _ => hc p)
  refine ⟨4 / c₀, div_pos (by norm_num) hc₀, ?_⟩
  intro p x δ hδ hsafe hnear
  have hd := (Metric.infDist_le_dist_of_mem (show p.val ∈ (↑sing : Set X) from p.property)
    (x := x))
  have hlt : 4 * δ < c₀ * dist x p.val := by
    have h := mul_lt_mul_of_pos_left (hsafe.trans_le hd) hc₀
    rwa [show c₀ * (4 / c₀ * δ) = 4 * δ by field_simp] at h
  have hdc : 0 < dist x p.val := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hc₀.le h
    nlinarith
  have hmin : c₀ ≤ c p := Finset.inf'_le c (Finset.mem_univ p)
  exact hm p x hdc hnear (4 * δ) (by positivity)
    (hlt.le.trans (mul_le_mul_of_nonneg_right hmin hdc.le))

#print axioms cone_nearby_safe_scale
#print axioms cone_nearby_metricFlatDisks
end Q32.FlatSurface.FourierParallel
