module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Bayes

/-!
# Gaussian report law and posterior kernel

Check the product normalizing factor, the observation density and
Bayes' formula against the Gaussian heat channel. Each window contributes
two independent real observations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory ProbabilityTheory StatisticalMechanics.FixedCenter.Five

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    {S : I × Fin 2 → Ω → ℝ}

def table (S : I × Fin 2 → Ω → ℝ) (ω : Ω) : I × Fin 2 → ℝ := fun u => S u ω

omit [Fintype I] in
theorem measurable_table (hS : ∀ u, Measurable (S u)) : Measurable (table S) :=
  Measurable.of_eval hS

omit [MeasurableSpace Ω] in
theorem gaussian_product (S : I × Fin 2 → Ω → ℝ) (y : I × Fin 2 → ℝ) (ω : Ω) :
    Heat.pdf 1 (table S ω) y =
      ((2 * Real.pi) ^ Fintype.card I)⁻¹ * likelihood S y ω := by
  simp only [Heat.pdf, table, gaussianPDFReal, one_pow, Real.toNNReal_one, NNReal.coe_one,
    mul_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, ← Real.exp_sum, ← Finset.sum_div,
    Finset.sum_neg_distrib, likelihood]
  rw [inv_pow, Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity)]

theorem marginal_eq_density (ν : ProbabilityMeasure Ω) (S : I × Fin 2 → Ω → ℝ) :
    marginal ν S = Heat.density ν.toMeasure (table S) 1 := by
  funext y
  simp only [marginal, Heat.density, gaussian_product, integral_const_mul]

theorem continuous_marginal (ν : ProbabilityMeasure Ω) (hS : ∀ u, Measurable (S u)) :
    Continuous (marginal ν S) := by
  rw [marginal_eq_density]
  exact Heat.continuous_density _ (measurable_table hS) 1

theorem posterior_eq_integral (ν : ProbabilityMeasure Ω) (hS : ∀ u, Measurable (S u))
    (y : I × Fin 2 → ℝ) (X : Ω → ℝ) :
    posterior ν S y X = ∫ ω, X ω ∂Heat.post ν.toMeasure (table S) 1 y := by
  rw [Heat.integral_post _ (measurable_table hS) one_pos, ← marginal_eq_density]
  simp only [gaussian_product, mul_left_comm (X _)
    (((2 * Real.pi) ^ Fintype.card I)⁻¹), integral_const_mul, marginal, posterior]
  rw [mul_div_mul_left _ _ (by positivity)]

omit [MeasurableSpace Ω] [Fintype I] in
theorem read_one (S : I × Fin 2 → Ω → ℝ) (p : Ω × (I × Fin 2 → ℝ)) :
    Heat.read (table S) 1 p = fun u => S u p.1 + p.2 u := by
  rw [Heat.read, one_smul]
  rfl

theorem observed (ν : ProbabilityMeasure Ω) (hS : ∀ u, Measurable (S u)) :
    MeasurePreserving (fun p : Ω × (I × Fin 2 → ℝ) => fun u => S u p.1 + p.2 u)
      (ν.toMeasure.prod (Mesh.Grid.noise I))
      (volume.withDensity (fun y => ENNReal.ofReal (marginal ν S y))) := by
  have he : (fun p : Ω × (I × Fin 2 → ℝ) => fun u => S u p.1 + p.2 u) =
      Heat.read (table S) 1 := (funext (read_one S)).symm
  rw [he, marginal_eq_density]
  exact ⟨Heat.measurable_read (measurable_table hS) _,
    Heat.observed_density _ (measurable_table hS) one_pos⟩

theorem report_preserving (ν : Mesh.Grid.Law) {T : Mesh.Grid.Table I}
    (hS : ∀ u, Measurable (T.signal u)) :
    MeasurePreserving (Function.uncurry (Mesh.Grid.report T))
      (ν.toMeasure.prod (Mesh.Grid.noise I))
      (volume.withDensity (fun y => ENNReal.ofReal (marginal ν T.signal y))) :=
  observed ν hS

/-- Conditioning the two-color Gaussian report. The test may depend on
both the hidden spin state and the whole observation table. -/
theorem bayes (ν : ProbabilityMeasure Ω) (hS : ∀ u, Measurable (S u))
    {f : Ω × (I × Fin 2 → ℝ) → ℝ} (hf : Measurable f)
    (hi : Integrable (fun p => f (p.1, fun u => S u p.1 + p.2 u))
      (ν.toMeasure.prod (Mesh.Grid.noise I))) :
    (∫ p, f (p.1, fun u => S u p.1 + p.2 u) ∂ν.toMeasure.prod (Mesh.Grid.noise I)) =
      ∫ y, posterior ν S y (fun ω => f (ω, y))
        ∂volume.withDensity (fun y => ENNReal.ofReal (marginal ν S y)) := by
  have hi' : Integrable (fun p => f (p.1, Heat.read (table S) 1 p))
      (ν.toMeasure.prod (Heat.noise (I × Fin 2))) := by
    simp only [read_one]
    exact hi
  have he := Heat.integral_read_eq_integral_post (measurable_table hS) one_pos hf hi'
  simp only [Heat.observed_density _ (measurable_table hS) one_pos,
    ← marginal_eq_density, read_one] at he
  simp only [posterior_eq_integral ν hS]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
