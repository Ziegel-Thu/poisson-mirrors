import FourierParallelWeakLimitTests

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- With the actual chart and actual test fixed, a mode whose coefficient is
`(gx+c*gy)/2` has an anti-linear pairing with the underlying source. Both the
angular mode k and its source j remain the original integer modes. -/
def Q32SignedModeFunctional (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : Prop :=
  ∀ (e : DirectionChart (RegularPart X sing)) (φ : Plane → ℝ)
    (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ) (_ : tsupport φ ⊆ e.val.target)
    (ψ : Direction → ℂ) (ht : MemLp (flowChartTest surface e φ ψ) 2 μ.liouville)
    (j k : ℤ) (c : ℂ),
    ∃ ℓ : PhaseL2 surface μ → ℂ, Continuous ℓ ∧
      ∀ (f : DirectionBundle surface.regularFlat → ℂ)
        (hf : MemLp f 2 μ.liouville) (W : PhaseL2 surface μ) (gx gy : Plane → ℂ),
        HasWeakDerivOn e.val.target 1 (chartCoeff surface.regularFlat f e j) gx →
        HasWeakDerivOn e.val.target Complex.I (chartCoeff surface.regularFlat f e j) gy →
        (chartPull surface.regularFlat W e =ᵐ[
          ((volume : Measure Plane).restrict e.val.target).prod angleHaar]
          fun w => fourier k w.2 * ((gx w.1 + c * gy w.1) / 2)) →
        firstLinearPairing surface μ (ht.toLp (flowChartTest surface e φ ψ)) W =
          ℓ (hf.toLp f)

theorem q32_modeP_from_signed_pairing
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (h : Q32SignedModeFunctional surface μ)
    (m : ℤ) (v : PhaseL2 surface μ) (hv : v ∈ chartTestVectors surface μ) :
    ∃ ℓ : PhaseL2 surface μ → ℂ, Continuous ℓ ∧
      ∀ (f : DirectionBundle surface.regularFlat → ℂ)
        (hf : MemLp f 2 μ.liouville) (P B : ℤ → PhaseL2 surface μ),
        HasFourierWeakDerivatives surface μ f P B →
          firstLinearPairing surface μ v (P (m - 2)) = ℓ (hf.toLp f) := by
  obtain ⟨e, φ, ψ, hφ, hc, hs, _, ht, rfl⟩ := hv
  obtain ⟨ℓ, hℓ, hrep⟩ := h e φ hφ hc hs ψ ht (m - 2) (m - 2 + 1) (-Complex.I)
  refine ⟨ℓ, hℓ, ?_⟩
  intro f hf P B hd
  obtain ⟨gx, gy, hx, hy, hp, _⟩ := hd e (m - 2)
  apply hrep f hf (P (m - 2)) gx gy hx hy
  simpa only [neg_mul, sub_eq_add_neg] using hp

theorem q32_modeB_from_signed_pairing
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (h : Q32SignedModeFunctional surface μ)
    (m : ℤ) (v : PhaseL2 surface μ) (hv : v ∈ chartTestVectors surface μ) :
    ∃ ℓ : PhaseL2 surface μ → ℂ, Continuous ℓ ∧
      ∀ (f : DirectionBundle surface.regularFlat → ℂ)
        (hf : MemLp f 2 μ.liouville) (P B : ℤ → PhaseL2 surface μ),
        HasFourierWeakDerivatives surface μ f P B →
          firstLinearPairing surface μ v (B m) = ℓ (hf.toLp f) := by
  obtain ⟨e, φ, ψ, hφ, hc, hs, _, ht, rfl⟩ := hv
  obtain ⟨ℓ, hℓ, hrep⟩ := h e φ hφ hc hs ψ ht m (m - 1) Complex.I
  refine ⟨ℓ, hℓ, ?_⟩
  intro f hf P B hd
  obtain ⟨gx, gy, hx, hy, _, hb⟩ := hd e m
  exact hrep f hf (B m) gx gy hx hy hb

#print axioms q32_modeP_from_signed_pairing
#print axioms q32_modeB_from_signed_pairing
end Q32.FlatSurface.FourierParallel
