import Q32CoefficientChartSupport
import Q32CoefficientShellSplit

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- A compact-support partition expressed intrinsically on the phase
bundle. The two cutoff jets are the phase-lifted Wirtinger derivatives. -/
structure Q32StokesPartition (surface : EuclideanConeSurface X sing)
    (C : Set (RegularPart X sing)) (N : ℕ) where
  chart : Fin N → DirectionChart (RegularPart X sing)
  weight : Fin N → RegularPhase surface → ℝ
  plus : Fin N → RegularPhase surface → ℂ
  minus : Fin N → RegularPhase surface → ℂ
  weight_one : ∀ q, directionProj surface.regularFlat q ∈ C → ∑ i, weight i q = 1
  plus_zero : ∀ q, directionProj surface.regularFlat q ∈ C → ∑ i, plus i q = 0
  minus_zero : ∀ q, directionProj surface.regularFlat q ∈ C → ∑ i, minus i q = 0

def q32_stokesWeightedTerm (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    (a f : PhaseL2 surface μ) (χ : RegularPhase surface → ℝ)
    (p : RegularPhase surface → ℂ) (z : RegularPhase surface) : ℂ :=
  star (a z) * (χ z • a z + p z * f z)

def Q32StokesPieceIdentity (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (p b f : PhaseL2 surface μ)
    (χ : RegularPhase surface → ℝ) (u v : RegularPhase surface → ℂ) : Prop :=
  let lhs := q32_stokesWeightedTerm surface μ p f χ u
  let rhs := q32_stokesWeightedTerm surface μ b f χ v
  Integrable lhs μ.liouville ∧ Integrable rhs μ.liouville ∧
    (∫ z, lhs z ∂μ.liouville) = ∫ z, rhs z ∂μ.liouville

/-- All global geometry for Stokes is isolated here: construct the genuine
partition together with its chart test identities. The next theorem
checks that these exact cancellable local identities suffice. -/
def Q32StokesWeightedCoverLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : Prop :=
  ∀ (w : PhaseL2 surface μ) (P B : ℤ → PhaseL2 surface μ),
    HasFourierWeakDerivatives surface μ w P B →
    ∀ (C : Set (RegularPart X sing)), IsCompact C →
      (∀ᵐ z ∂μ.liouville, directionProj surface.regularFlat z ∉ C → w z = 0) →
      ∃ (N : ℕ) (U : Q32StokesPartition surface C N),
        ∀ (i : Fin N) (j : ℤ),
          Q32StokesPieceIdentity surface μ (P j) (B j) (angularProjection surface μ j w)
            (U.weight i) (U.plus i) (U.minus i)

private theorem q32_stokes_sum_phase_norm {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (a : Lp ℂ 2 ν) :
    (∫ z, star (a z) * a z ∂ν) = (‖a‖ ^ 2 : ℝ) := by
  have hf : MemLp (fun z => a z) 2 ν := Lp.memLp a
  have h := Q32.integral_norm_sq_eq_L2_norm_sq (fun z => a z) hf
  rw [Lp.toLp_coeFn a hf] at h
  change (∫ z, (starRingEnd ℂ (a z)) * a z ∂ν) = _
  simp_rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  exact (integral_complex_ofReal (f := fun z => ‖a z‖ ^ 2)).trans (congrArg Complex.ofReal h)

theorem q32_stokes_of_weighted_cover (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    (hCover : Q32StokesWeightedCoverLeaf surface μ) : Q32CoefficientStokesLeaf surface μ := by
  intro w P B hcompact hD j
  obtain ⟨C,hC,hSupp⟩ := hcompact
  obtain ⟨N,U,hU⟩ := hCover w P B hD C hC hSupp
  let f := angularProjection surface μ j w
  let l (i : Fin N) := q32_stokesWeightedTerm surface μ (P j) f (U.weight i) (U.plus i)
  let r (i : Fin N) := q32_stokesWeightedTerm surface μ (B j) f (U.weight i) (U.minus i)
  have hl (i : Fin N) : Integrable (l i) μ.liouville := (hU i j).1
  have hr (i : Fin N) : Integrable (r i) μ.liouville := (hU i j).2.1
  have hi (i : Fin N) : (∫ z, l i z ∂μ.liouville) = ∫ z, r i z ∂μ.liouville := (hU i j).2.2
  have hZ := q32_actual_modes_keep_closed_regular_support surface μ w P B hD C hC.isClosed hSupp j
  have hs (a : PhaseL2 surface μ) (v : Fin N → RegularPhase surface → ℂ)
      (ha : ∀ᵐ z ∂μ.liouville, directionProj surface.regularFlat z ∉ C → a z = 0)
      (hv : ∀ z, directionProj surface.regularFlat z ∈ C → ∑ i, v i z = 0) :
      ∀ᵐ z ∂μ.liouville, ∑ i, q32_stokesWeightedTerm surface μ a f (U.weight i) (v i) z =
        star (a z) * a z := by
    filter_upwards [ha] with z hz
    by_cases hzC : directionProj surface.regularFlat z ∈ C
    · unfold q32_stokesWeightedTerm
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_mul,
        U.weight_one z hzC, hv z hzC,one_smul,zero_mul,add_zero]
    · simp [q32_stokesWeightedTerm,hz hzC]
  have hsl := hs (P j) U.plus (hZ.mono fun z hz h => (hz h).1) U.plus_zero
  have hsr := hs (B j) U.minus (hZ.mono fun z hz h => (hz h).2) U.minus_zero
  have he : (∫ z, star (P j z) * P j z ∂μ.liouville) =
      ∫ z, star (B j z) * B j z ∂μ.liouville := by
    calc
      _ = ∫ z, ∑ i, l i z ∂μ.liouville := integral_congr_ae (Filter.EventuallyEq.symm hsl)
      _ = ∑ i, ∫ z, l i z ∂μ.liouville :=
        integral_finsetSum _ (fun i _ => hl i)
      _ = ∑ i, ∫ z, r i z ∂μ.liouville := Finset.sum_congr rfl (fun i _ => hi i)
      _ = ∫ z, ∑ i, r i z ∂μ.liouville :=
        (integral_finsetSum _ (fun i _ => hr i)).symm
      _ = _ := integral_congr_ae hsr
  rw [q32_stokes_sum_phase_norm μ.liouville (P j),
    q32_stokes_sum_phase_norm μ.liouville (B j)] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective he)

#print axioms q32_stokes_of_weighted_cover
end Q32.FlatSurface.FourierParallel
