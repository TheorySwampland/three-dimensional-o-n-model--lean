module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Score
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Gaussian

/-! The raw two-color score has exactly the sum of the velocity variances as second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ}
    {V : I → Axis → Fin 2 → Ω → ℝ} {i : I} {b : Axis}

local notation "Noise" => (I × Fin 2 → ℝ)

open StatisticalMechanics.FixedCenter.Large.Window (integral_linear_sq)

def rawScore (S : I × Fin 2 → Ω → ℝ) (V : I → Axis → Fin 2 → Ω → ℝ)
    (i : I) (b : Axis) (p : Ω × Noise) : ℝ :=
  score S V (fun u => S u p.1 + p.2 u) i b p.1

omit [Fintype I] [MeasurableSpace Ω] in
theorem rawScore_eq (S : I × Fin 2 → Ω → ℝ) (V : I → Axis → Fin 2 → Ω → ℝ)
    (i : I) (b : Axis) (p : Ω × Noise) :
    rawScore S V i b p = ∑ j : Fin 2, V i b j p.1 * p.2 (i, j) := by
  simp only [rawScore, score, add_sub_cancel_left, mul_comm _ (V i b _ _)]

omit [MeasurableSpace Ω] in
theorem rawScore_sq (S : I × Fin 2 → Ω → ℝ) (V : I → Axis → Fin 2 → Ω → ℝ)
    (i : I) (b : Axis) (ω : Ω) :
    Integrable (fun ξ => rawScore S V i b (ω, ξ) ^ 2) (Mesh.Grid.noise I) ∧
    (∫ ξ, rawScore S V i b (ω, ξ) ^ 2 ∂Mesh.Grid.noise I) = ∑ j, V i b j ω ^ 2 := by
  classical
  let d (k : I × Fin 2) := if k.1 = i then V i b k.2 ω else 0
  have he (ξ : Noise) : (∑ k, d k * ξ k) = rawScore S V i b (ω, ξ) := by
    rw [rawScore_eq, Fintype.sum_prod_type]
    simp only [d, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  have hm : (∑ k, d k ^ 2) = ∑ j, V i b j ω ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [d, ite_pow]
  have h := integral_linear_sq d
  simp only [he, hm] at h
  exact h

theorem integral_rawScore_sq (S : I × Fin 2 → Ω → ℝ)
    (hV : ∀ j, Integrable (fun ω => V i b j ω ^ 2) ν.toMeasure)
    (hm : ∀ j, Measurable (V i b j)) :
    Integrable (fun p => rawScore S V i b p ^ 2) (ν.toMeasure.prod (Mesh.Grid.noise I)) ∧
      (∫ p, rawScore S V i b p ^ 2 ∂ν.toMeasure.prod (Mesh.Grid.noise I)) =
        ∑ j, ∫ ω, V i b j ω ^ 2 ∂ν.toMeasure := by
  have hy : Measurable (rawScore S V i b) := by
    simp_rw [show rawScore S V i b = _ from funext (rawScore_eq S V i b)]
    exact Finset.measurable_fun_sum _ fun j _ =>
      ((hm j).comp measurable_fst).mul ((measurable_pi_apply _).comp measurable_snd)
  have he : Integrable (fun p => rawScore S V i b p ^ 2)
      (ν.toMeasure.prod (Mesh.Grid.noise I)) := by
    refine (integrable_prod_iff (hy.pow_const 2).aestronglyMeasurable).mpr
      ⟨.of_forall fun ω => (rawScore_sq S V i b ω).1, ?_⟩
    simp only [Real.norm_of_nonneg (sq_nonneg _), (rawScore_sq S V i b _).2]
    exact integrable_finsetSum _ fun j _ => hV j
  refine ⟨he, ?_⟩
  rw [integral_prod _ he]
  simp only [(rawScore_sq S V i b _).2]
  exact integral_finsetSum _ fun j _ => hV j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
