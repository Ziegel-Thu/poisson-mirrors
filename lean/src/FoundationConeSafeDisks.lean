import FoundationConeGeodesics
import FoundationConeAtlas
import FoundationDirectionBundle

noncomputable section
open Set
open scoped NNReal ENNReal
namespace Q32Legacy

private def OrientedFlatLocalMap {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace Plane M] [ChartedSpace Plane N] (e : OpenPartialHomeomorph M N) : Prop :=
  ∀ (i : DirectionChart M) (j : DirectionChart N),
    LocallyOrientedRigid ((i.val.symm.trans e).trans j.val) ((i.val.symm.trans e).trans j.val).source

private def planeIdentityChart : DirectionChart Plane :=
  ⟨OpenPartialHomeomorph.refl Plane, by simp⟩

/-- Output specification; the original regular subtype, metric and atlas are retained. -/
def CenteredFlatBall {X : Type*} [MetricSpace X] (bad : X → Prop)
    [ChartedSpace Plane {x : X // ¬ bad x}] (x : X) (ρ : ℝ) : Prop :=
  ∃ hρ : 0 < ρ,
  ∃ hnv : ∀ y ∈ Metric.ball x ρ, ¬ bad y,
  ∃ e : OpenPartialHomeomorph {y : X // ¬ bad y} Plane,
    e.source = {q | q.val ∈ Metric.ball x ρ} ∧
    e.target = Metric.ball (0 : Plane) ρ ∧
    e ⟨x, hnv x (Metric.mem_ball_self hρ)⟩ = 0 ∧
    Isometry (fun q : e.source => e q.val) ∧
    OrientedFlatLocalMap e ∧
    ∃ E : ↥(Metric.ball x ρ) ≃ᵢ ↥(Metric.ball (0 : Plane) ρ),
      ∀ u, (E u).val = e ⟨u.val, hnv u.val u.property⟩

/-- C077: two-sided full-ball restriction followed by an oriented translation. -/
theorem centeredFlatBall_of_chart
    {X : Type*} [MetricSpace X] {bad : X → Prop}
    [ChartedSpace Plane {x : X // ¬ bad x}]
    (e : OpenPartialHomeomorph {x : X // ¬ bad x} Plane)
    (he : OrientedFlatLocalMap e)
    (hi : Isometry (fun q : e.source => e q.val))
    (x : X) (ρ : ℝ) (hρ : 0 < ρ)
    (hnv : ∀ y ∈ Metric.ball x ρ, ¬ bad y)
    (hs : ∀ q : {y : X // ¬ bad y}, q.val ∈ Metric.ball x ρ → q ∈ e.source)
    (ht : Metric.ball (e ⟨x, hnv x (Metric.mem_ball_self hρ)⟩) ρ ⊆ e.target) :
    CenteredFlatBall bad x ρ := by
  classical
  let xc : {y : X // ¬ bad y} := ⟨x, hnv x (Metric.mem_ball_self hρ)⟩
  let c : Plane := e xc
  let U : Set {y : X // ¬ bad y} := {q | q.val ∈ Metric.ball x ρ}
  have hU : IsOpen U := Metric.isOpen_ball.preimage continuous_subtype_val
  have hxc : xc ∈ U := Metric.mem_ball_self hρ
  have hdist (q : {y : X // ¬ bad y}) (hq : q ∈ e.source) :
      dist (e q) c = dist q.val x := by
    exact hi.dist_eq ⟨q, hq⟩ ⟨xc, hs xc hxc⟩
  let g : OrientedRigidMotion := ⟨0, -c⟩
  let f := (e.restr U).trans g.toIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph
  have hfapply (q : {y : X // ¬ bad y}) : f q = e q - c := by
    simp [f, g, OrientedRigidMotion.toIsometryEquiv, OrientedRigidMotion.apply,
      OrientedRigidMotion.rotation, sub_eq_add_neg]
  have hfsource : f.source = U := by
    simp [f, hU.interior_eq,
      inter_eq_right.mpr (show U ⊆ e.source from fun q hq => hs q hq)]
  have hsubdist (z : Plane) : dist (z - c) 0 = dist z c := by
    simpa using (dist_sub_right z c c)
  have hadddist (z : Plane) : dist (z + c) c = dist z 0 := by
    simpa using (dist_add_right z (0 : Plane) c)
  have hftarget : f.target = Metric.ball (0 : Plane) ρ := by
    rw [← f.image_source_eq_target, hfsource]
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [Metric.mem_ball, hfapply, hsubdist, hdist q (hs q hq)]
      exact hq
    · intro hz
      have hzt : z + c ∈ e.target := by
        apply ht
        change dist (z + c) c < ρ
        simpa [hadddist] using hz
      let q := e.symm (z + c)
      have hqs : q ∈ e.source := e.map_target hzt
      have hq : q ∈ U := by
        change dist q.val x < ρ
        rw [← hdist q hqs, show e q = z + c from e.right_inv hzt, hadddist]
        exact hz
      refine ⟨q, hq, ?_⟩
      rw [hfapply, show e q = z + c from e.right_inv hzt]
      simp
  have hfi : Isometry (fun q : f.source => f q.val) := by
    apply Isometry.of_dist_eq
    intro p q
    have hpU : p.val ∈ U := by simpa only [← hfsource] using p.property
    have hqU : q.val ∈ U := by simpa only [← hfsource] using q.property
    have hp : p.val ∈ e.source := hs p.val hpU
    have hq : q.val ∈ e.source := hs q.val hqU
    have hg := g.isometry.dist_eq (e p.val) (e q.val)
    have heq := hi.dist_eq ⟨p.val, hp⟩ ⟨q.val, hq⟩
    change dist (g.apply (e p.val)) (g.apply (e q.val)) = dist p.val.val q.val.val
    exact hg.trans heq
  have hforient : OrientedFlatLocalMap f := by
    intro i j
    have hj : j.val = OpenPartialHomeomorph.refl Plane := chartedSpaceSelf_atlas.mp j.property
    let T := (i.val.symm.trans e).trans planeIdentityChart.val
    let T' := (i.val.symm.trans f).trans j.val
    have hT : LocallyOrientedRigid T T.source := he i planeIdentityChart
    have hsubset : T'.source ⊆ T.source := by
      intro z hz
      simp only [T', T, OpenPartialHomeomorph.trans_source, mem_inter_iff,
        mem_preimage] at hz ⊢
      simp only [hj, planeIdentityChart, OpenPartialHomeomorph.refl_source, mem_univ,
        and_true] at hz ⊢
      have hzU : i.val.symm z ∈ U := by simpa only [← hfsource] using hz.2
      exact ⟨hz.1, hs _ hzU⟩
    intro z hz
    obtain ⟨V, hV, hzV, hVT, a, ha⟩ := hT z (hsubset hz)
    refine ⟨V ∩ T'.source, hV.inter T'.open_source, ⟨hzV, hz⟩,
      inter_subset_right, g.comp a, ?_⟩
    intro w hw
    have haw := ha hw.1
    change j.val (f (i.val.symm w)) = (g.comp a).apply w
    rw [hj]
    change g.apply (e (i.val.symm w)) = (g.comp a).apply w
    rw [OrientedRigidMotion.comp_apply]
    congr 1
  refine ⟨hρ, hnv, f, hfsource, hftarget, ?_, hfi, hforient, ?_⟩
  · change f xc = 0
    simp [hfapply, c]
  · let E : ↥(Metric.ball x ρ) ≃ᵢ ↥(Metric.ball (0 : Plane) ρ) :=
      { toFun := fun u => ⟨f ⟨u.val, hnv u.val u.property⟩, by
          rw [← hftarget]
          apply f.map_source
          rw [hfsource]
          exact u.property⟩
        invFun := fun v => ⟨(f.symm v.val).val, by
          have hv : v.val ∈ f.target := by simpa only [hftarget] using v.property
          have hx := f.map_target hv
          rw [hfsource] at hx
          exact hx⟩
        left_inv := by
          intro u
          apply Subtype.ext
          have hu : (⟨u.val, hnv u.val u.property⟩ : {y : X // ¬ bad y}) ∈ f.source := by
            rw [hfsource]
            exact u.property
          change (f.symm (f ⟨u.val, hnv u.val u.property⟩)).val = u.val
          exact congrArg (fun q : {y : X // ¬ bad y} => q.val) (f.left_inv hu)
        right_inv := by
          intro v
          apply Subtype.ext
          exact f.right_inv (by simpa only [hftarget] using v.property)
        isometry_toFun := by
          apply Isometry.of_dist_eq
          intro u v
          exact hfi.dist_eq ⟨⟨u.val, hnv u.val u.property⟩, by rw [hfsource]; exact u.property⟩
            ⟨⟨v.val, hnv v.val v.property⟩, by rw [hfsource]; exact v.property⟩ }
    exact ⟨E, fun _ => rfl⟩


/-- C077: recentering allows equality in the radius containment bound. -/
theorem CenteredFlatBall.recenter
    {X : Type*} [MetricSpace X] {bad : X → Prop}
    [ChartedSpace Plane {x : X // ¬ bad x}]
    {x : X} {R : ℝ} (h : CenteredFlatBall bad x R)
    (y : X) (ρ : ℝ) (hρ : 0 < ρ) (hsub : dist y x + ρ ≤ R) :
    CenteredFlatBall bad y ρ := by
  rcases h with ⟨hR, hnv, e, hsource, htarget, hcenter, hi, he, E, hE⟩
  have hy : y ∈ Metric.ball x R := by
    rw [Metric.mem_ball]
    linarith
  have hsmall : Metric.ball y ρ ⊆ Metric.ball x R := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    have htri := dist_triangle z y x
    linarith
  have hnv' : ∀ z ∈ Metric.ball y ρ, ¬ bad z := by
    intro z hz
    exact hnv z (hsmall hz)
  have hs : ∀ q : {z : X // ¬ bad z}, q.val ∈ Metric.ball y ρ → q ∈ e.source := by
    intro q hq
    rw [hsource]
    exact hsmall hq
  have hyS : (⟨y, hnv y hy⟩ : {z : X // ¬ bad z}) ∈ e.source := by
    rw [hsource]
    exact hy
  have hxS : (⟨x, hnv x (Metric.mem_ball_self hR)⟩ : {z : X // ¬ bad z}) ∈ e.source := by
    rw [hsource]
    exact Metric.mem_ball_self hR
  have hydist : dist (e ⟨y, hnv y hy⟩) (0 : Plane) = dist y x := by
    have hd := hi.dist_eq ⟨⟨y, hnv y hy⟩, hyS⟩
      ⟨⟨x, hnv x (Metric.mem_ball_self hR)⟩, hxS⟩
    simpa only [Subtype.dist_eq, hcenter] using hd
  apply centeredFlatBall_of_chart e he hi y ρ hρ hnv' hs
  intro p hp
  have hpold : p ∈ e.target := by
    rw [htarget, Metric.mem_ball]
    have hp' : dist p (e ⟨y, hnv y hy⟩) < ρ := hp
    have htri := dist_triangle p (e ⟨y, hnv y hy⟩) (0 : Plane)
    rw [hydist] at htri
    linarith
  have hpS : e.symm p ∈ e.source := e.map_target hpold
  have hpback : (e.symm p).val ∈ Metric.ball y ρ := by
    rw [Metric.mem_ball]
    have hd := hi.dist_eq ⟨e.symm p, hpS⟩ ⟨⟨y, hnv y hy⟩, hyS⟩
    have hd' : dist p (e ⟨y, hnv y hy⟩) = dist (e.symm p).val y := by
      simpa only [e.right_inv hpold, Subtype.dist_eq] using hd
    have hp' : dist p (e ⟨y, hnv y hy⟩) < ρ := hp
    exact hd'.symm.trans_lt hp'
  rw [← e.right_inv hpold]
  exact e.map_source (hs (e.symm p) hpback)


/-- Radial lower bound for an angle separated from zero, including the clipped π endpoint. -/
private theorem coneSafe_cosine_lower (r s : ℝ≥0) (η t : ℝ)
    (hη : 0 < η) (hηπ : η ≤ Real.pi / 2) (hηt : η ≤ t) (htπ : t ≤ Real.pi) :
    (r : ℝ) * Real.sin η ≤ coneCosineLength r s t := by
  have hηbound : (r : ℝ) * Real.sin η ≤ coneCosineLength r s η := by
    unfold coneCosineLength
    apply Real.le_sqrt_of_sq_le
    have hidentity :
        ((s : ℝ) - (r : ℝ) * Real.cos η) ^ 2 +
            ((r : ℝ) * Real.sin η) ^ 2 =
          (r : ℝ) ^ 2 + (s : ℝ) ^ 2 - 2 * (r : ℝ) * (s : ℝ) * Real.cos η := by
      linear_combination (r : ℝ) ^ 2 * (Real.cos_sq_add_sin_sq η)
    rw [← hidentity]
    nlinarith [sq_nonneg ((s : ℝ) - (r : ℝ) * Real.cos η)]
  exact hηbound.trans (coneCosineLength_mono r s hη.le hηt htπ)

/-- The complete cone ball lies in an actual narrow sector, not just a local source germ. -/
private theorem coneSafe_source_ball {a : ℝ} [Fact (0 < a)]
    (r : ℝ≥0) (hr : 0 < r) (θ η : ℝ) (hη : 0 < η)
    (hw : 2 * η < min (a / 2) Real.pi) :
    Metric.ball (coneRawMk a r (θ : AddCircle a))
      ((Real.sin η / 2) * (r : ℝ)) ⊆ coneSector a (θ - η) (θ + η) := by
  have hηπ : η ≤ Real.pi / 2 := by
    have h := lt_of_lt_of_le hw (min_le_right (a / 2) Real.pi)
    linarith
  have hηltπ : η < Real.pi := by linarith [Real.pi_pos]
  have hsin : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη hηltπ
  have hr' : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hsmall : (Real.sin η / 2) * (r : ℝ) < (r : ℝ) * Real.sin η := by
    nlinarith [mul_pos hr' hsin]
  have hvertexbound : (Real.sin η / 2) * (r : ℝ) < (r : ℝ) := by
    have h := Real.sin_le_one η
    nlinarith
  intro x hx
  obtain ⟨⟨s, φ⟩, rfl⟩ := Quotient.exists_rep x
  have hx' : dist (coneRawMk a s φ) (coneRawMk a r (θ : AddCircle a)) <
      (Real.sin η / 2) * (r : ℝ) := hx
  have hs : 0 < s := by
    by_contra hn
    have hs0 : s = 0 := le_antisymm (not_lt.mp hn) bot_le
    subst s
    have hv : coneRawMk a 0 φ = coneRawVertex a := by
      apply (coneRawMk_eq_iff 0 0 φ 0).2
      exact ⟨rfl, Or.inl rfl⟩
    rw [hv, dist_comm, coneRaw_dist_eq, coneRawDist_vertex, coneRawRadius_mk] at hx'
    linarith
  obtain ⟨d, hd, hdist, hperiod⟩ :=
    coneRaw_exists_shortest_angle (θ : AddCircle a) φ
  have hformula : dist (coneRawMk a r (θ : AddCircle a)) (coneRawMk a s φ) =
      coneCosineLength r s (min Real.pi (dist φ (θ : AddCircle a))) := by
    rw [coneRaw_dist_eq, coneRawDist_mk, dist_comm (θ : AddCircle a) φ]
    rfl
  have hcut : min Real.pi (dist φ (θ : AddCircle a)) < η := by
    by_contra hn
    have hlower := coneSafe_cosine_lower r s η
      (min Real.pi (dist φ (θ : AddCircle a))) hη hηπ (not_lt.mp hn)
      (min_le_left _ _)
    rw [← hformula, dist_comm] at hlower
    linarith
  have hcircle : dist φ (θ : AddCircle a) < η := by
    rcases min_lt_iff.mp hcut with hp | hp
    · linarith
    · exact hp
  have hdsmall : |d| < η := by rw [hdist]; exact hcircle
  have hφ : ((θ + d : ℝ) : AddCircle a) = φ := by
    rw [AddCircle.coe_add, hd]
    abel
  refine ⟨s, hs, θ + d, ⟨?_, ?_⟩, ?_⟩
  · have hd' := abs_lt.mp hdsmall
    linarith [hd'.1]
  · have hd' := abs_lt.mp hdsmall
    linarith [hd'.2]
  · rw [hφ]
    rfl


/-- The entire same-radius plane ball lies in the actual target sector. -/
private theorem coneSafe_target_ball (r : ℝ≥0) (hr : 0 < r)
    (θ η : ℝ) (hη : 0 < η) (hηπ : 2 * η < Real.pi) :
    Metric.ball (coneSectorPolar r θ) ((Real.sin η / 2) * (r : ℝ)) ⊆
      conePlaneSector (θ - η) (θ + η) := by
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hηltπ : η < Real.pi := by linarith [Real.pi_pos]
  have hsin : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη hηltπ
  have hrsin : 0 < (r : ℝ) * Real.sin η := mul_pos hrR hsin
  intro z hz
  have hdist : ‖z - coneSectorPolar r θ‖ < (Real.sin η / 2) * (r : ℝ) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hz
  let w : ℂ := Complex.exp (((-(θ - η) : ℝ) : ℂ) * Complex.I) * z
  have hw : ‖w - coneSectorPolar r η‖ < (Real.sin η / 2) * (r : ℝ) := by
    have heq : Complex.exp (((-(θ - η) : ℝ) : ℂ) * Complex.I) *
        coneSectorPolar r θ = coneSectorPolar r η := by
      rw [coneSectorPolar_rotate]
      congr 1
      ring
    calc
      _ = ‖Complex.exp (((-(θ - η) : ℝ) : ℂ) * Complex.I) *
          (z - coneSectorPolar r θ)‖ := by rw [mul_sub, heq]
      _ = ‖z - coneSectorPolar r θ‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      _ < _ := hdist
  let w₂ : ℂ := Complex.exp (((-(2 * η) : ℝ) : ℂ) * Complex.I) * w
  have hw₂ : ‖w₂ - coneSectorPolar r (-η)‖ < (Real.sin η / 2) * (r : ℝ) := by
    have heq : Complex.exp (((-(2 * η) : ℝ) : ℂ) * Complex.I) *
        coneSectorPolar r η = coneSectorPolar r (-η) := by
      rw [coneSectorPolar_rotate]
      congr 1
      ring
    calc
      _ = ‖Complex.exp (((-(2 * η) : ℝ) : ℂ) * Complex.I) *
          (w - coneSectorPolar r η)‖ := by rw [mul_sub, heq]
      _ = ‖w - coneSectorPolar r η‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      _ < _ := hw
  have himw : 0 < w.im := by
    have h := (Complex.abs_im_le_norm (w - coneSectorPolar r η)).trans_lt hw
    simp only [Complex.sub_im, coneSectorPolar] at h
    have h' := (abs_lt.mp h).1
    linarith
  have himw₂ : w₂.im < 0 := by
    have h := (Complex.abs_im_le_norm (w₂ - coneSectorPolar r (-η))).trans_lt hw₂
    simp only [Complex.sub_im, coneSectorPolar, Real.sin_neg] at h
    have h' := (abs_lt.mp h).2
    linarith
  have hcross : 0 < w.re * Real.sin (2 * η) - w.im * Real.cos (2 * η) := by
    have heq : w₂.im = w.im * Real.cos (2 * η) - w.re * Real.sin (2 * η) := by
      change (Complex.exp (((-(2 * η) : ℝ) : ℂ) * Complex.I) * w).im = _
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Real.sin_neg, Real.cos_neg, zero_mul, mul_zero, add_zero, zero_add, mul_one]
      ring
    linarith
  have hwsector : w ∈ coneClosedPlaneSector 0 (2 * η) :=
    (coneClosedPlaneSector_zero_iff (by linarith) hηπ w).2 ⟨himw.le, hcross.le⟩
  obtain ⟨s, φ, hφ, hwrepr⟩ := hwsector
  have hsR : 0 < (s : ℝ) := by
    have him := himw
    rw [hwrepr] at him
    change 0 < (s : ℝ) * Real.sin φ at him
    by_contra h
    have hs0 : (s : ℝ) = 0 := by linarith [NNReal.coe_nonneg s]
    rw [hs0, zero_mul] at him
    exact (lt_irrefl 0) him
  have hφ0 : 0 < φ := by
    by_contra h
    have hp : φ = 0 := by linarith [hφ.1]
    rw [hwrepr, hp] at himw
    simp [coneSectorPolar] at himw
  have hφu : φ < 2 * η := by
    by_contra h
    have hp : φ = 2 * η := by linarith [hφ.2]
    rw [hwrepr, hp] at hcross
    simp only [coneSectorPolar] at hcross
    nlinarith
  refine ⟨s, by exact_mod_cast hsR, φ + (θ - η), ⟨by linarith, by linarith⟩, ?_⟩
  apply mul_left_cancel₀ (Complex.exp_ne_zero (((-(θ - η) : ℝ) : ℂ) * Complex.I))
  change w = Complex.exp (((-(θ - η) : ℝ) : ℂ) * Complex.I) *
    coneSectorPolar s (φ + (θ - η))
  rw [hwrepr, coneSectorPolar_rotate]
  congr 1
  ring


/-- C074 / paper p3 §2.1: a cone-angle-dependent proportional complete flat ball. -/
theorem coneSafeDisks (a : ℝ) [Fact (0 < a)] :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ x : ConeRaw a, x ≠ coneRawVertex a →
        CenteredFlatBall (fun y => y = coneRawVertex a) x (c * (coneRawRadius x : ℝ)) := by
  let η : ℝ := min (a / 8) (Real.pi / 4)
  have ha : 0 < a := Fact.out
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηa : η ≤ a / 8 := min_le_left _ _
  have hηπ : η ≤ Real.pi / 4 := min_le_right _ _
  have hwidth : 2 * η < min (a / 2) Real.pi := by
    apply lt_min <;> linarith [Real.pi_pos]
  have hsin : 0 < Real.sin η :=
    Real.sin_pos_of_pos_of_lt_pi hη (by linarith [Real.pi_pos])
  let c : ℝ := Real.sin η / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c < 1 := by
    dsimp [c]
    linarith [Real.sin_le_one η]
  refine ⟨c, hc, hc1, ?_⟩
  intro x hx
  obtain ⟨⟨r, α⟩, rfl⟩ := Quotient.exists_rep x
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective α
  change coneRawMk a r (θ : AddCircle a) ≠ coneRawVertex a at hx
  change CenteredFlatBall (fun y => y = coneRawVertex a)
    (coneRawMk a r (θ : AddCircle a)) (c * (r : ℝ))
  have hr0 : r ≠ 0 := by
    intro hr
    apply hx
    apply (coneRawRadius_eq_zero_iff (coneRawMk a r (θ : AddCircle a))).mp
    simpa using hr
  have hr : 0 < r := lt_of_le_of_ne bot_le (Ne.symm hr0)
  have hrR : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hlt : θ - η < θ + η := by linarith
  have hw : (θ + η) - (θ - η) < min (a / 2) Real.pi := by linarith
  let e := coneRegularChart (a := a) (θ - η) (θ + η) hlt hw
  have he : OrientedFlatLocalMap e := by
    intro i j
    have hj : j.val = OpenPartialHomeomorph.refl Plane :=
      chartedSpaceSelf_atlas.mp j.property
    rw [hj, OpenPartialHomeomorph.trans_refl]
    exact orientedFlatAtlas_transition_locallyRigid (coneRegularOrientedFlatAtlas a)
      i.property (coneRegularChart_mem_atlas (θ - η) (θ + η) hlt hw)
  have hi : Isometry (fun q : e.source => e q.val) :=
    coneRegularChart_isometry (θ - η) (θ + η) hlt hw
  have hρ : 0 < c * (r : ℝ) := mul_pos hc hrR
  have hsector : Metric.ball (coneRawMk a r (θ : AddCircle a)) (c * (r : ℝ)) ⊆
      coneSector a (θ - η) (θ + η) := by
    simpa [c] using coneSafe_source_ball r hr θ η hη hwidth
  have hnv : ∀ y ∈ Metric.ball (coneRawMk a r (θ : AddCircle a)) (c * (r : ℝ)),
      y ≠ coneRawVertex a := by
    intro y hy
    obtain ⟨s, hs, φ, hφ, hyrepr⟩ := hsector hy
    intro hbad
    have hz := (coneRawRadius_eq_zero_iff y).2 hbad
    rw [hyrepr, coneRawRadius_mk] at hz
    exact (ne_of_gt hs) hz
  have hs : ∀ q : ConeRegular a,
      q.val ∈ Metric.ball (coneRawMk a r (θ : AddCircle a)) (c * (r : ℝ)) →
      q ∈ e.source := by
    intro q hq
    rw [show e.source = {q : ConeRegular a | q.val ∈ coneSector a (θ - η) (θ + η)} from
      coneRegularChart_source (θ - η) (θ + η) hlt hw]
    exact hsector hq
  apply centeredFlatBall_of_chart e he hi (coneRawMk a r (θ : AddCircle a))
    (c * (r : ℝ)) hρ hnv hs
  have hcenter : e ⟨coneRawMk a r (θ : AddCircle a),
      hnv _ (Metric.mem_ball_self hρ)⟩ = coneSectorPolar r θ := by
    exact coneRegularChart_apply_mk (θ - η) (θ + η) hlt hw r hr
      ⟨by linarith, by linarith⟩ _
  rw [hcenter, show e.target = conePlaneSector (θ - η) (θ + η) from
    coneRegularChart_target (θ - η) (θ + η) hlt hw]
  simpa [c] using coneSafe_target_ball r hr θ η hη
    (lt_of_lt_of_le hwidth (min_le_right _ _))

#print axioms CenteredFlatBall
#print axioms centeredFlatBall_of_chart
#print axioms CenteredFlatBall.recenter
#print axioms coneSafe_cosine_lower
#print axioms coneSafe_source_ball
#print axioms coneSafe_target_ball
#print axioms coneSafeDisks
end Q32Legacy
