import Q32ModeLocalTransport

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_integratedKoopman_ae (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (b : PhaseL2 surface μ) (t : ℝ) :
    (fun z => integratedKoopman surface μ F t b z) =ᵐ[μ.liouville]
      (fun z => ∫ r in (0 : ℝ)..t, b (F.map r z)) := by
  letI : ProperSpace X := surface.proper
  letI := regularPhase_secondCountable surface
  letI := regularPhase_sigmaFinite surface μ
  let Q (p : ℝ × RegularPhase surface) := b (F.map p.1 p.2)
  have hQ : Measurable Q := (Lp.stronglyMeasurable b).measurable.comp F.measurable
  have hi (r : ℝ) : (fun z => koopman surface μ F r b z) =ᵐ[μ.liouville]
      (fun z => Q (r,z)) := Lp.coeFn_compMeasurePreserving b (F.preserving r)
  have hcont : Continuous (fun r : ℝ => koopman surface μ F r b) := regularFlow_Lp_pullback_continuous surface μ F b
  by_cases ht : 0 ≤ t
  · have h := bochner_l2_ae_pointwise (fun r : ℝ => koopman surface μ F r b) ((hcont.intervalIntegrable (μ := (volume : Measure ℝ)) 0 t).1) Q hQ hi
    simpa only [integratedKoopman_apply, intervalIntegral.integral_of_le ht, Q] using h
  · have h := bochner_l2_ae_pointwise (fun r : ℝ => koopman surface μ F r b) ((hcont.intervalIntegrable (μ := (volume : Measure ℝ)) 0 t).2) Q hQ hi
    rw [integratedKoopman_apply, intervalIntegral.integral_of_ge (le_of_not_ge ht)]
    filter_upwards [Lp.coeFn_neg (∫ r in Ioc t 0, koopman surface μ F r b), h] with z hz h'
    rw [intervalIntegral.integral_of_ge (le_of_not_ge ht)]
    exact hz.trans (congrArg Neg.neg h')

/-- The orbit increment identity for almost every starting point at each
fixed time suffices for the genuine strong generator equation. -/
theorem q32_strongGraph_of_ae_increment (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (a b : PhaseL2 surface μ)
    (h : ∀ t : ℝ, ∀ᵐ z ∂μ.liouville,
      a (F.map t z) - a z = ∫ r in (0 : ℝ)..t, b (F.map r z)) :
    HasDerivAt (fun t : ℝ => koopman surface μ F t a) b 0 := by
  apply generator_of_integrated_orbit
  intro t
  apply Lp.ext
  filter_upwards [q32_integratedKoopman_ae surface μ F b t,
    Lp.coeFn_sub (koopman surface μ F t a) a,
    Lp.coeFn_compMeasurePreserving a (F.preserving t),h t] with z hb hs hk hi
  change koopman surface μ F t a z = a (F.map t z) at hk
  rw [hb,hs,Pi.sub_apply,hk]
  exact hi.symm

def Q32LocalIncrementLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) : Prop :=
  ∀ a b : PhaseL2 surface μ, HasLocalTransport surface a b →
    ∀ t : ℝ, ∀ᵐ z ∂μ.liouville,
      a (F.map t z) - a z = ∫ r in (0 : ℝ)..t, b (F.map r z)

theorem q32_localToGraph_of_increment (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (h : Q32LocalIncrementLeaf surface μ F) : Q32LocalToGraphLeaf surface μ F := by
  intro a b hlocal
  exact q32_strongGraph_of_ae_increment surface μ F a b (h a b hlocal)

#print axioms q32_integratedKoopman_ae
#print axioms q32_strongGraph_of_ae_increment
#print axioms q32_localToGraph_of_increment
end Q32.FlatSurface.FourierParallel
