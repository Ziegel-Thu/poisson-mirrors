import Q32ParityGraphAssembly
import Q32PositionPairing

/-! Composition-only interface for the original first limit.
Each named leaf is an explicit argument, not an axiom or accepted proof. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]


/-- The genuine weak Fourier data supply angular types, including the
transverse endpoint, and the genuine per-mode transport graphs. -/
def Q32ModeGraphLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) : Prop :=
  ∀ (f : DirectionBundle surface.regularFlat → ℂ) (hf : MemLp f 2 μ.liouville)
    (P B : ℤ → PhaseL2 surface μ), HasFourierWeakDerivatives surface μ f P B →
    (∀ j, AngularMode surface μ (j+1) (P j)) ∧
    (∀ j, AngularMode surface μ (j-1) (B j)) ∧
    (∀ j, HasDerivAt (fun t : ℝ =>
      koopman surface μ F t (angularProjection surface μ j (hf.toLp f))) (P j + B j) 0)

/-- Finite-scale data at fixed s. The graph relation is for actual
smoothed averages. Closeness is measured before smoothing, and no
all-mode square sum of coefficient gradients is assumed. -/
structure Q32FirstScaleFamily (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (a B : PhaseL2 surface μ) (m : ℤ) (K : Set X) (H C s : ℝ) where
  δ : ℕ → ℝ
  raw : ℕ → PhaseL2 surface μ
  smooth : ℕ → PhaseL2 surface μ
  speed : ℕ → PhaseL2 surface μ
  P : ℕ → ℤ → PhaseL2 surface μ
  B' : ℕ → ℤ → PhaseL2 surface μ
  δzero : Tendsto δ atTop (𝓝 0)
  raw_bdd : ∀ n, ‖raw n‖ ≤ ‖a‖
  raw_close : ∀ n, ‖raw n - a‖ ≤ C * Real.sqrt (s + δ n ^ 2)
  raw_support : ∀ n, ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → raw n z = 0
  raw_height : ∀ n, ∀ᵐ z ∂μ.liouville, ‖raw n z‖ ≤ H
  smooth_bdd : ∀ n, ‖smooth n‖ ≤ ‖a‖
  smooth_compare : ∀ w : PhaseL2 surface μ, Tendsto
    (fun n => inner ℂ w (smooth n - raw n)) atTop (𝓝 0)
  smooth_graph : ∀ n, HasDerivAt (fun t : ℝ => koopman surface μ F t (smooth n))
    (speed n) 0
  speed_zero : Tendsto speed atTop (𝓝 0)
  weakD : ∀ n, HasFourierWeakDerivatives surface μ (smooth n) (P n) (B' n)
  coeff_bdd : ∀ n, UniformCoefficientBound surface μ (P n) (B' n) (C / Real.sqrt s)
  pair_zero : Tendsto (fun n => firstLinearPairing surface μ B
    (transverseMode surface μ (P n) (B' n) m)) atTop (𝓝 0)

/-- Construction from an actual graph tail, including the geometry with
no cone points. The uniform C is chosen before s. -/
def Q32ScaleConstructionLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (a E : PhaseL2 surface μ) (K : Set X) (H : ℝ) (m : ℤ) : Prop :=
  IsCompact K → 0 ≤ H → FlowInvariant F a →
  (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → a z = 0) →
  (∀ᵐ z ∂μ.liouville, ‖a z‖ ≤ H) →
  AngularMode surface μ (m-1) E →
  (∃ u : PhaseL2 surface μ, HasDerivAt (fun t : ℝ => koopman surface μ F t u) E 0) →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s →
    Nonempty (Q32FirstScaleFamily surface μ F a E m K H C s)

/-- Weak compactness and identification only: the scale construction,
energy estimates, and endpoint convergence are inputs, not reproved here. -/
def Q32FirstExtractionLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (a E : PhaseL2 surface μ) (K : Set X) (H : ℝ) (m : ℤ) : Prop :=
  ∀ C s : ℝ, 0 ≤ C → 0 < s → Q32FirstScaleFamily surface μ F a E m K H C s →
    ∃ g : PhaseL2 surface μ, ∃ Pg Bg : ℤ → PhaseL2 surface μ,
      (∀ᵐ z ∂μ.liouville, ‖g z‖ ≤ H) ∧
      (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → g z = 0) ∧
      HasLocalTransport surface g 0 ∧
      ‖g - a‖ ≤ C * Real.sqrt s ∧
      HasFourierWeakDerivatives surface μ g Pg Bg ∧
      UniformCoefficientBound surface μ Pg Bg (C / Real.sqrt s) ∧
      firstLinearPairing surface μ E (transverseMode surface μ Pg Bg m) = 0

 theorem q32_first_limit_of_three_leaves
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ)
    (f : DirectionBundle surface.regularFlat → ℂ)
    (hbdd : MemLp f ∞ μ.liouville) (hf : MemLp f 2 μ.liouville)
    (hinv : FlowInvariant F f)
    (K : Set X) (hK : IsCompact K)
    (hsupport : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → f z = 0)
    (H : ℝ) (hH : 0 ≤ H) (hnorm : ∀ᵐ z ∂μ.liouville, ‖f z‖ ≤ H)
    (P B : ℤ → PhaseL2 surface μ)
    (hder : HasFourierWeakDerivatives surface μ f P B)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ UniformCoefficientBound surface μ P B C)
    (hrec : ∀ j : ℤ, P j + B (j + 2) = 0) (m : ℤ)
    (modeGraph : Q32ModeGraphLeaf surface μ F)
    (scales : Q32ScaleConstructionLeaf surface μ F (hf.toLp f) (B m) K H m)
    (extract : Q32FirstExtractionLeaf surface μ F (hf.toLp f) (B m) K H m) :
        ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℝ, 0 < s →
      ∃ g : PhaseL2 surface μ, ∃ Pg Bg : ℤ → PhaseL2 surface μ,
        (∀ᵐ z ∂μ.liouville, ‖g z‖ ≤ H) ∧
        (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → g z = 0) ∧
        HasLocalTransport surface g 0 ∧
        ‖g - hf.toLp f‖ ≤ A * Real.sqrt s ∧
        HasFourierWeakDerivatives surface μ g Pg Bg ∧
        (‖Pg (m - 2)‖ ≤ A / Real.sqrt s ∧ ‖Bg m‖ ≤ A / Real.sqrt s) ∧
        firstLinearPairing surface μ (B m) (transverseMode surface μ Pg Bg m) = 0 := by
  have hae := hf.coeFn_toLp
  have hinva : FlowInvariant F (hf.toLp f) := by
    intro t
    filter_upwards [hae, (F.preserving t).quasiMeasurePreserving.tendsto_ae hae, hinv t]
      with z hz htz hi
    change (hf.toLp f) (F.map t z) = (hf.toLp f) z
    change (hf.toLp f) (F.map t z) = f (F.map t z) at htz
    exact htz.trans (hi.trans hz.symm)
  have hKa : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → (hf.toLp f) z = 0 := by
    filter_upwards [hae,hsupport] with z hz hs
    simpa only [hz] using hs
  have hHa : ∀ᵐ z ∂μ.liouville, ‖(hf.toLp f) z‖ ≤ H := by
    filter_upwards [hae,hnorm] with z hz hs
    simpa only [hz] using hs
  obtain ⟨hP,hB,hmode⟩ := modeGraph f hf P B hder
  obtain ⟨C₀,_,hC₀⟩ := hbound
  have hTail := parityTail_graph_of_mode_graphs surface μ F (hf.toLp f) P B m C₀
    (fun j => (hC₀ j).1) hP hrec hmode
  obtain ⟨C,hC,hstage⟩ := scales hK hH hinva hKa hHa (hB m) ⟨_,hTail⟩
  refine ⟨C,hC,?_⟩
  intro s hs
  obtain ⟨st⟩ := hstage s hs
  obtain ⟨g,Pg,Bg,hH',hK',hlocal,hclose,hD,hbounds,hpair⟩ := extract C s hC hs st
  exact ⟨g,Pg,Bg,hH',hK',hlocal,hclose,hD,⟨(hbounds (m-2)).1,(hbounds m).2⟩,hpair⟩

#print axioms q32_first_limit_of_three_leaves
end Q32.FlatSurface.FourierParallel
