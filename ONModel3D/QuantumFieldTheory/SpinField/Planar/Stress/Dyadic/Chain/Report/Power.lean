module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Envelope

/-! # Projection of a mixed moment on a frequency vector -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Report

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
  {ν : ProbabilityMeasure Ω} {S T : I → Ω → ℝ} {c B R δ : ℝ} {n : ℕ}

def phase (S : I → Ω → ℝ) (ξ : I → ℝ) (ω : Ω) : ℝ := ∑ i, ξ i * S i ω

theorem measurable_phase (h : ∀ i, Posterior.Controlled ν c B (S i)) (ξ : I → ℝ) :
    Measurable (phase S ξ) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (h i).measurable

omit [MeasurableSpace Ω] in
theorem phase_power (S : I → Ω → ℝ) (ξ : I → ℝ) (ω : Ω) (m : ℕ) :
    (phase S ξ ω) ^ m =
      ∑ i : Fin m → I, (∏ j, ξ (i j)) * ∏ j, S (i j) ω := by
  have h := Fintype.prod_sum (κ := fun _ : Fin m => I)
    (fun _ i => ξ i * S i ω)
  simpa only [phase, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib]
    using h

theorem power_integrable (hc : 0 < c) (h : ∀ i, Posterior.Controlled ν c B (S i))
    (ξ : I → ℝ) (m : ℕ) :
    Integrable (fun ω => (phase S ξ ω) ^ m) ν.toMeasure := by
  simp only [phase_power]
  exact integrable_finsetSum _ fun i _ => (word_integrable hc h i).const_mul _

theorem integral_power (hc : 0 < c) (h : ∀ i, Posterior.Controlled ν c B (S i))
    (ξ : I → ℝ) (m : ℕ) :
    (∫ ω, phase S ξ ω ^ m ∂ν.toMeasure) = ∑ i : Fin m → I,
      (∏ j, ξ (i j)) * ∫ ω, ∏ j, S (i j) ω ∂ν.toMeasure := by
  simp only [phase_power]
  rw [integral_finsetSum _ (fun i _ => (word_integrable hc h i).const_mul _)]
  simp_rw [integral_const_mul]

theorem Moments.power (h : Moments ν S T n δ)
    (hc : 0 < c) (hs : ∀ i, Posterior.Controlled ν c B (S i))
    (ht : ∀ i, Posterior.Controlled ν c B (T i))
    (ξ : I → ℝ) {m : ℕ} (hm : m < n) :
    |(∫ ω, phase S ξ ω ^ m ∂ν.toMeasure) - (∫ ω, phase T ξ ω ^ m ∂ν.toMeasure)| ≤
      (∑ i, |ξ i|) ^ m * δ := by
  rw [integral_power hc hs, integral_power hc ht, ← Finset.sum_sub_distrib]
  have he := Fintype.prod_sum (κ := fun _ : Fin m => I) (fun _ i => |ξ i|)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
  rw [he, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left (h m hm i) (Finset.prod_nonneg fun _ _ => abs_nonneg _)

omit [MeasurableSpace Ω] in
theorem exp_phase (hc : 0 < c) (S : I → Ω → ℝ) (ξ : I → ℝ) (ω : Ω) :
    Real.exp (2 * |phase S ξ ω|) ≤
      Real.exp ((∑ i, |ξ i|) ^ 2 / c) * mass c S ω := by
  obtain ⟨A, _, ha, he⟩ := mass_max c S ω
  have h : |phase S ξ ω| ≤ (∑ i, |ξ i|) * A := by
    rw [phase, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha i) (abs_nonneg _)
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))).trans
    ((young hc _ _).trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le))

end Report

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
