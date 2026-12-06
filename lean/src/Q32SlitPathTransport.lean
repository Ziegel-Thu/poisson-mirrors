import Q32OpenHalfConeLength
import GeometryLocalIsometryLength

noncomputable section
open Set
open scoped NNReal ENNReal unitInterval
namespace Q32Legacy

local instance : Fact (0 < 2 * (2 * Real.pi)) := ⟨mul_pos two_pos Real.two_pi_pos⟩

abbrev Q32SlitWedge := ConeWedgeOpen (2 * Real.pi)
abbrev Q32SlitCone := ConeRaw (2 * (2 * Real.pi))

/-- The slit chart is a homeomorphism with ordinary local isometries, and
transports the radial coordinate to ordinary Euclidean norm. -/
structure Q32SlitTransport where
  chart : Q32SlitWedge ≃ₜ ↥positiveRealSlit
  polar : ∀ (u : Q32SlitWedge) (r : ℝ≥0) (θ : ℝ), 0 < r → θ ∈ Ioo 0 (2 * Real.pi) →
    u.val = coneRawMk (2 * (2 * Real.pi)) r (θ : AddCircle (2 * (2 * Real.pi))) →
    (chart u).val = coneSectorPolar r θ
  radius : ∀ u : Q32SlitWedge, ‖(chart u).val‖ = (coneRawRadius u.val : ℝ)
  localIso : ∀ u : Q32SlitWedge, ∃ B : Set Q32SlitWedge, IsOpen B ∧ u ∈ B ∧
    Isometry (fun w : B => chart w.val)

theorem q32_slitTransport_exists : Nonempty Q32SlitTransport := by
  obtain ⟨H,hH,hlocal⟩ := exists_coneWedgeSlitHomeomorph
  refine ⟨⟨H,hH,?_,?_⟩⟩
  · intro u
    obtain ⟨r,hr,θ,hθ,he⟩ := u.property
    rw [hH u r θ hr hθ he,he,coneRawRadius_mk,q32_polar_norm]
  · intro u
    obtain ⟨B,hB,hu,hi⟩ := hlocal u
    exact ⟨B,hB,hu,fun x y => hi x y⟩

theorem q32_slitTransport_invLocal (F : Q32SlitTransport) (u : ↥positiveRealSlit) :
    ∃ B : Set ↥positiveRealSlit, IsOpen B ∧ u ∈ B ∧
      Isometry (fun w : B => F.chart.symm w.val) := by
  obtain ⟨U,hU,hu,hiso⟩ := F.localIso (F.chart.symm u)
  let B := F.chart.symm ⁻¹' U
  refine ⟨B,hU.preimage F.chart.symm.continuous,hu,?_⟩
  intro a b
  have h := hiso ⟨F.chart.symm a.val,a.property⟩ ⟨F.chart.symm b.val,b.property⟩
  simpa only [Homeomorph.apply_symm_apply,Subtype.edist_eq] using h.symm

theorem q32_slitTransport_pathLength (F : Q32SlitTransport) {u v : Q32SlitWedge}
    (γ : Path u v) :
    pathELength (γ.map F.chart.continuous) = pathELength γ :=
  pathELength_map_local_isometry _ F.chart.continuous F.localIso γ

theorem q32_slitTransport_invPathLength (F : Q32SlitTransport) {u v : ↥positiveRealSlit}
    (γ : Path u v) :
    pathELength (γ.map F.chart.symm.continuous) = pathELength γ :=
  pathELength_map_local_isometry _ F.chart.symm.continuous (q32_slitTransport_invLocal F) γ

theorem q32_slitTransport_nearMin (F : Q32SlitTransport) (u v : Q32SlitWedge)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ γ : Path (F.chart u) (F.chart v),
      pathELength γ ≤ edist u.val v.val + ENNReal.ofReal ε ∧
      ∀ t, ‖(γ t).val‖ ≤ max (coneRawRadius u.val : ℝ) (coneRawRadius v.val : ℝ) := by
  obtain ⟨A,hA,hmem⟩ := q32_openWedge_near_min (2 * Real.pi) Real.two_pi_pos u v ε hε
  let B : Path u v := {
    toFun := fun t => ⟨A t,(hmem t).1⟩
    continuous_toFun := A.continuous.subtype_mk _
    source' := Subtype.ext A.source
    target' := Subtype.ext A.target }
  refine ⟨B.map F.chart.continuous,?_,fun t => ?_⟩
  · rw [q32_slitTransport_pathLength]
    exact hA
  · change ‖(F.chart (B t)).val‖ ≤ _
    rw [F.radius]
    exact (hmem t).2

#print axioms q32_slitTransport_exists
#print axioms q32_slitTransport_invPathLength
#print axioms q32_slitTransport_nearMin
end Q32Legacy
