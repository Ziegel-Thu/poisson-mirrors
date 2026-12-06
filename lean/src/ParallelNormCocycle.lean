import ParallelChartMeasure

/-! The true normalized Fourier integrals transform by the actual unit
character of the chart-angle cocycle. The integral identities also respect
the total Bochner integral convention, so no pointwise integrability of every
exceptional angular fiber is claimed. -/

noncomputable section
open Set MeasureTheory

namespace Q32.FlatSurface.ParallelNormGlue

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem fourierCoeff_shift (γ : Direction) (F : Direction → ℂ) (j : ℤ) :
    fourierCoeff (fun θ : Direction => F (θ - γ)) j =
      fourier (-j) γ * fourierCoeff F j := by
  dsimp only [Direction, Real.Angle] at γ F ⊢
  have hshift (θ : AddCircle (2 * Real.pi)) :
      fourier (-j) (θ + γ) = fourier (-j) θ * fourier (-j) γ := by
    simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  unfold fourierCoeff
  simp only [smul_eq_mul]
  change (∫ θ : AddCircle (2 * Real.pi), fourier (-j) θ * F (θ - γ)
      ∂(AddCircle.haarAddCircle (T := 2 * Real.pi))) =
    fourier (-j) γ *
      ∫ θ : AddCircle (2 * Real.pi), fourier (-j) θ * F θ
        ∂(AddCircle.haarAddCircle (T := 2 * Real.pi))
  calc
    _ = ∫ θ : AddCircle (2 * Real.pi), fourier (-j) (θ + γ) * F ((θ + γ) - γ)
        ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
      symm
      exact integral_add_right_eq_self
        (fun θ : AddCircle (2 * Real.pi) => fourier (-j) θ * F (θ - γ)) γ
    _ = ∫ θ : AddCircle (2 * Real.pi),
        fourier (-j) γ * (fourier (-j) θ * F θ)
        ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
      apply integral_congr_ae
      filter_upwards [] with θ
      rw [add_sub_cancel_right, hshift]
      ring
    _ = _ := by rw [integral_const_mul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem chartCoeff_at_source (h : OrientedFlatAtlas M) (f : DirectionBundle h → ℂ)
    (e : DirectionChart M) (j : ℤ) (p : M) (hp : p ∈ e.val.source) :
    chartCoeff h f e j (e.val p) =
      fourierCoeff (fun θ : Direction => f (directionMk h e p hp θ)) j := by
  unfold chartCoeff localFourierCoeff
  apply congrArg (fun F : Direction → ℂ => fourierCoeff F j)
  funext θ
  exact chartPull_parallelChartProductMap h f e (⟨p, hp⟩, θ)

theorem chartCoeff_norm_overlap (h : OrientedFlatAtlas M) (f : DirectionBundle h → ℂ)
    (ei ej : DirectionChart M) (j : ℤ) (p : M)
    (hi : p ∈ ei.val.source) (hj : p ∈ ej.val.source) :
    ‖chartCoeff h f ei j (ei.val p)‖ = ‖chartCoeff h f ej j (ej.val p)‖ := by
  let γ := (flatChartMotion h ei.property ej.property p hi hj).angle
  have hfield : (fun θ : Direction => f (directionMk h ej p hj θ)) =
      (fun θ : Direction => f (directionMk h ei p hi (θ - γ))) := by
    funext θ
    apply congrArg f
    symm
    apply Quotient.sound
    refine ⟨rfl, ?_⟩
    change θ = θ - γ + γ
    exact (sub_add_cancel θ γ).symm
  rw [chartCoeff_at_source h f ei j p hi, chartCoeff_at_source h f ej j p hj, hfield]
  have ht := fourierCoeff_shift γ (fun θ : Direction => f (directionMk h ei p hi θ)) j
  have hnorm : ‖fourier (-j) γ‖ = 1 := by
    rw [fourier_apply]
    exact Circle.norm_coe _
  have hnormt := congrArg norm ht
  have hmul : ‖fourier (-j) γ *
      fourierCoeff (fun θ : Direction => f (directionMk h ei p hi θ)) j‖ =
      ‖fourierCoeff (fun θ : Direction => f (directionMk h ei p hi θ)) j‖ := by
    rw [norm_mul, hnorm, one_mul]
  exact (hnormt.trans hmul).symm

#print axioms fourierCoeff_shift
#print axioms chartCoeff_at_source
#print axioms chartCoeff_norm_overlap
end Q32.FlatSurface.ParallelNormGlue
