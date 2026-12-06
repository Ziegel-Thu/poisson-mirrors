import BilliardEscapeCriteria
import BilliardMeasurable

/-! Deterministic half of the §5 axial counterexample. The probabilistic half
must still establish the two walls and absence of nonvertical impacts for the
actual half-horizontal/half-vertical marked Poisson law. -/

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Q32.Billiard

private theorem axis_velocity_east : velocity (0 : Direction) = (1 : Plane) := by
  simp [velocity]

private theorem axis_velocity_west : velocity (Real.pi : Direction) = (-1 : Plane) := by
  apply Complex.ext <;> simp [velocity, Real.Angle.coe_toCircle, Real.Angle.cos_coe_pi,
    Real.Angle.sin_coe_pi]

private theorem axis_ray_east (x t : ℝ) :
    ray ((x : ℂ), (0 : Direction)) t = ((x + t : ℝ) : ℂ) := by
  simp [ray, axis_velocity_east, Complex.real_smul]

private theorem axis_ray_west (x t : ℝ) :
    ray ((x : ℂ), (Real.pi : Direction)) t = ((x - t : ℝ) : ℂ) := by
  simp [ray, axis_velocity_west, Complex.real_smul, sub_eq_add_neg]

private theorem vertical_reflection_east :
    reflect ((Real.pi / 2 : ℝ) : Inclination) (0 : Direction) = (Real.pi : Direction) := by
  rw [reflect, doubleInclination_coe, sub_zero]
  ring_nf

private theorem vertical_reflection_west :
    reflect ((Real.pi / 2 : ℝ) : Inclination) (Real.pi : Direction) = 0 := by
  have h : doubleInclination ((Real.pi / 2 : ℝ) : Inclination) = (Real.pi : Direction) := by
    simpa [reflect] using vertical_reflection_east
  rw [reflect, h, sub_self]

private def inAxisStrip (l r : ℝ) (s : FlightState) : Prop :=
  ∃ x : ℝ, s.pose.1 = (x : ℂ) ∧ l ≤ x ∧ x ≤ r ∧ s.status ≠ .free ∧
    (s.status = .live →
      (s.pose.2 = (0 : Direction) ∧ x < r) ∨
      (s.pose.2 = (Real.pi : Direction) ∧ l < x))

private theorem axisStep_from_first_or_invalid
    (E : MirrorEnvironment) (l r x : ℝ) (s : FlightState)
    (hLive : s.status = .live) (hx : s.pose.1 = (x : ℂ)) (hl : l ≤ x) (hr : x ≤ r)
    (hWall : ∃ t : ℝ, 0 < t ∧ ray s.pose t ∈ E.mirrors)
    (hFlight : ∀ τ : ℝ, FirstContact E s.pose τ →
      ∃ y : ℝ, ray s.pose τ = (y : ℂ) ∧ l ≤ y ∧ y ≤ r ∧
        ∀ i : E.Index, OrdinaryContact E (ray s.pose τ) s.pose.2 i →
        (reflect (E.mirror i).inclination s.pose.2 = (0 : Direction) ∧ y < r) ∨
        (reflect (E.mirror i).inclination s.pose.2 = (Real.pi : Direction) ∧ l < y)) :
    inAxisStrip l r (step E s) := by
  classical
  by_cases hfirst : ∃ τ : ℝ, FirstContact E s.pose τ
  · let τ := hfirst.choose
    have hτ : FirstContact E s.pose τ := hfirst.choose_spec
    obtain ⟨y,hy,hyl,hyr,hyOrd⟩ := hFlight τ hτ
    have hstep : step E s =
        if hi : ∃ i : E.Index, OrdinaryContact E (ray s.pose τ) s.pose.2 i then
          ⟨s.clock + ⟨τ, le_of_lt hτ.1⟩,
            (ray s.pose τ, reflect (E.mirror hi.choose).inclination s.pose.2), .live⟩
        else ⟨s.clock + ⟨τ, le_of_lt hτ.1⟩, (ray s.pose τ, s.pose.2), .singular⟩ := by
      simp only [step, hLive, dif_pos hfirst, τ]
    rw [hstep]
    split_ifs with hi
    · exact ⟨y, hy, hyl, hyr, by simp, fun _ => hyOrd hi.choose hi.choose_spec⟩
    · exact ⟨y, hy, hyl, hyr, by simp, fun h => by contradiction⟩
  · have hnfree : ¬ FreeFrom E s.pose := by
      obtain ⟨t,ht,hm⟩ := hWall
      exact fun hh => hh t ht hm
    rw [step_live_nonminimal E s hLive hfirst hnfree]
    exact ⟨x, hx, hl, hr, by simp, fun h => by contradiction⟩

private theorem axisStrip_step (E : MirrorEnvironment) (l r : ℝ)
    (hleft : (l : ℂ) ∈ E.mirrors) (hright : (r : ℂ) ∈ E.mirrors)
    (hvertical : ∀ (i : E.Index) (y : ℝ), (y : ℂ) ∈ (E.mirror i).carrier →
      (E.mirror i).inclination = ((Real.pi / 2 : ℝ) : Inclination))
    (s : FlightState) (hs : inAxisStrip l r s) :
    inAxisStrip l r (step E s) := by
  obtain ⟨x,hx,hlx,hxr,hnfree,hdir⟩ := hs
  cases hstatus : s.status with
  | free => exact (hnfree hstatus).elim
  | singular => rw [step_of_singular E s hstatus]; exact ⟨x,hx,hlx,hxr,hnfree,hdir⟩
  | invalid => rw [step_of_invalid E s hstatus]; exact ⟨x,hx,hlx,hxr,hnfree,hdir⟩
  | live =>
    have hver (y : ℝ) (i : E.Index) (hi : (y : ℂ) ∈ (E.mirror i).relativeInterior) :=
      hvertical i y (by
        obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective (E.mirror i).inclination
        rw [(E.mirror i).relativeInterior_of_angle θ hθ] at hi
        rw [(E.mirror i).carrier_of_angle θ hθ]
        exact (openSegment_subset_segment ℝ _ _) hi)
    rcases hdir hstatus with ⟨hθ,hnr⟩ | ⟨hθ,hnl⟩
    · have hpose : s.pose = ((x : ℂ), (0 : Direction)) := Prod.ext hx hθ
      have hwall : ray s.pose (r-x) ∈ E.mirrors := by
        rw [hpose, axis_ray_east, show x + (r-x) = r by ring]; exact hright
      apply axisStep_from_first_or_invalid E l r x s hstatus hx hlx hxr
        ⟨r-x, sub_pos.mpr hnr, hwall⟩
      intro τ hτ
      have ht : τ ≤ r-x := le_of_not_gt fun hh => hτ.2.2 _ (sub_pos.mpr hnr) hh hwall
      have hy : ray s.pose τ = ((x+τ : ℝ) : ℂ) := by rw [hpose, axis_ray_east]
      refine ⟨x+τ,hy,by linarith [hτ.1],by linarith,?_⟩
      intro i hi
      have hi' := hi.1
      rw [hy] at hi'
      right
      exact ⟨by rw [hver (x+τ) i hi', hθ, vertical_reflection_east], by linarith [hτ.1]⟩
    · have hpose : s.pose = ((x : ℂ), (Real.pi : Direction)) := Prod.ext hx hθ
      have hwall : ray s.pose (x-l) ∈ E.mirrors := by
        rw [hpose, axis_ray_west, show x - (x-l) = l by ring]; exact hleft
      apply axisStep_from_first_or_invalid E l r x s hstatus hx hlx hxr
        ⟨x-l, sub_pos.mpr hnl, hwall⟩
      intro τ hτ
      have ht : τ ≤ x-l := le_of_not_gt fun hh => hτ.2.2 _ (sub_pos.mpr hnl) hh hwall
      have hy : ray s.pose τ = ((x-τ : ℝ) : ℂ) := by rw [hpose, axis_ray_west]
      refine ⟨x-τ,hy,by linarith,by linarith [hτ.1],?_⟩
      intro i hi
      have hi' := hi.1
      rw [hy] at hi'
      left
      exact ⟨by rw [hver (x-τ) i hi', hθ, vertical_reflection_west], by linarith [hτ.1]⟩

/-- The actual recursively defined billiard cannot escape along the horizontal
line if there are walls on both sides and only vertical mirrors meet the line.
No regularity of a first hit is assumed: a singular trajectory is not counted
as an escape by the model. -/
theorem axis_no_escape_between_walls (E : MirrorEnvironment)
    (l r : ℝ) (hl : l < 0) (hr : 0 < r)
    (hleft : (l : ℂ) ∈ E.mirrors) (hright : (r : ℂ) ∈ E.mirrors)
    (hvertical : ∀ (i : E.Index) (y : ℝ), (y : ℂ) ∈ (E.mirror i).carrier →
      (E.mirror i).inclination = ((Real.pi / 2 : ℝ) : Inclination)) :
    ¬ TrueEscape E ((0 : Plane), (0 : Direction)) := by
  intro h
  obtain ⟨hreg, hh⟩ := (trueEscape_iff_countable E
    ((0 : Plane), (0 : Direction))).mp h
  have H (n : ℕ) : inAxisStrip l r (state E ((0 : Plane), (0 : Direction)) n) := by
    induction n with
    | zero =>
      simp only [state, initialState, if_pos hreg.1]
      exact ⟨0, by simp, hl.le, hr.le, by simp, fun _ => Or.inl ⟨rfl, hr⟩⟩
    | succ n ih => exact axisStrip_step E l r hleft hright hvertical _ ih
  rcases hh with ⟨n, hn⟩ | hb
  · obtain ⟨_,_,_,_,hf,_⟩ := H n
    exact hf hn
  · obtain ⟨N, hN⟩ := exists_nat_gt (max (-l) r)
    obtain ⟨n, hn⟩ := hb N
    obtain ⟨x,hx,hxl,hxr,_,_⟩ := H n
    rw [hx, Complex.norm_real, Real.norm_eq_abs] at hn
    have hx1 := le_max_left (-l) r
    have hx2 := le_max_right (-l) r
    rcases le_total x 0 with hneg | hpos
    · rw [abs_of_nonpos hneg] at hn
      linarith
    · rw [abs_of_nonneg hpos] at hn
      linarith

#print axioms axis_no_escape_between_walls
end Q32.Billiard
