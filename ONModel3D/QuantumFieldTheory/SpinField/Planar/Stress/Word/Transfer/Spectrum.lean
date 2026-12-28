module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Power
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Moment

/-! Uniform bounds for the holomorphic interpolation of reflected covariances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Transfer

open QFTInfra.LatticeMaximalCorrelation MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics Prism.Spectrum

private abbrev I := Set.Icc (0 : ℝ) 1

private def expectation (m : FiniteMeasure I) : C(I, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t, f t ∂m.toMeasure
      map_add' := fun f g => integral_add
        (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun a f => integral_smul a f }
    (m.toMeasure.real Set.univ) (by
      intro f
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const (ae_of_all _ f.norm_coe_le_norm))

/-- Half-plane interpolation with the original zeroth moment as bound. -/
theorem diagonal (n : Normal) {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
    [IsFiniteMeasure μ] {A : Set Site} {k : ℤ} {F : Configuration S → ℝ}
    (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (hs : A ⊆ {x | k ≤ n.ht x}) (hF : IsLocalL2 μ A F) :
    ∃ P : ℂ → ℂ, (∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ P z) ∧
      (∀ z : ℂ, 0 < z.re → ‖P z‖ ≤ n.pair μ k F F 0) ∧
      ∀ j : ℕ, 0 < j → P j = (n.pair μ k F F j : ℂ) := by
  obtain ⟨m, hm⟩ := Stiffness.Continuity.pair_moments n hμ hA hs hF
  refine ⟨(expectation m) ∘ cpow,
    fun z hz => (expectation m).differentiableAt.comp z (differentiableAt_cpow hz), ?_, ?_⟩
  · intro z hz
    change ‖∫ t, cpow z t ∂m.toMeasure‖ ≤ _
    rw [← hm 0]
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one]
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun t => ?_)).trans
      (one_mul _).le
    rw [cpow_apply hz, Complex.norm_cpow_eq_rpow_re_of_nonneg t.property.1 hz.ne']
    exact Real.rpow_le_one t.property.1 t.property.2 hz.le
  · intro j hj
    have hj' : 0 < (j : ℂ).re := by simpa using hj
    change (∫ t, cpow j t ∂m.toMeasure) = _
    rw [← hm j, ← integral_complex_ofReal]
    simp only [cpow_apply hj', Complex.cpow_natCast, Complex.ofReal_pow]

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
