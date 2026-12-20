module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cross

/-! Coefficient domination of the second moment of a complex finite
sum when all pairwise integrals of its real summands are nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory
open scoped ComplexConjugate

variable {N : ℕ+} {ι : Type} [Fintype ι]

private theorem integral_prod_sum {K : Type} [RCLike K]
    (ν : ProbabilityMeasure (SpinConfiguration N)) (f g : ι → SpinConfiguration N → K)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    (∫ σ, (∑ i, f i σ) * ∑ j, g j σ ∂ν.toMeasure) =
      ∑ i, ∑ j, ∫ σ, f i σ * g j σ ∂ν.toMeasure := by
  have hi (i j) : Integrable (fun σ => f i σ * g j σ) ν.toMeasure :=
    ((hf i).mul (hg j)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j

theorem meanSquare_dominated (ν : ProbabilityMeasure (SpinConfiguration N))
    (X : ι → SpinConfiguration N → ℝ) (hX : ∀ i, Continuous (X i))
    (hpos : ∀ i j, 0 ≤ ∫ σ, X i σ * X j σ ∂ν.toMeasure)
    (c : ι → ℂ) (d : ι → ℝ) (h : ∀ i, ‖c i‖ ≤ d i) :
    meanSquare ν (fun σ => ∑ i, (X i σ : ℂ) * c i) ≤
      ∫ σ, (∑ i, X i σ * d i)^2 ∂ν.toMeasure := by
  let F (i) (σ) := (X i σ : ℂ) * c i
  let G (i) (σ) := X i σ * d i
  have hf (i) : Continuous (F i) := (Complex.continuous_ofReal.comp (hX i)).mul_const _
  have hg (i) : Continuous (G i) := (hX i).mul_const _
  have he : meanSquare ν (fun σ => ∑ i, F i σ) =
      ‖∫ σ, (∑ i, F i σ) * ∑ j, conj (F j σ) ∂ν.toMeasure‖ := by
    simp only [← map_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal,
      Complex.norm_real,Real.norm_eq_abs]
    exact (abs_of_nonneg (meanSquare_nonneg ν (fun σ => ∑ i, F i σ))).symm
  change meanSquare ν (fun σ => ∑ i, F i σ) ≤ ∫ σ, (∑ i, G i σ)^2 ∂ν.toMeasure
  rw [he,integral_prod_sum ν F (fun i σ => conj (F i σ)) hf (fun i => (hf i).star)]
  simp_rw [sq]
  rw [integral_prod_sum ν G G hg hg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  have h1 (σ) : F i σ * conj (F j σ) =
      ((X i σ * X j σ : ℝ) : ℂ) * (c i * conj (c j)) := by
    simp [F]
    ring
  have h2 (σ) : G i σ * G j σ = (X i σ * X j σ) * (d i * d j) := by unfold G; ring
  simp only [h1,h2,integral_mul_const,integral_complex_ofReal,norm_mul,Complex.norm_conj,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hpos i j)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h i) (h j) (norm_nonneg _)
    ((norm_nonneg _).trans (h i))) (hpos i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
