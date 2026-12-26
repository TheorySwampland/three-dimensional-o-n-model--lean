module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Definition

/-! Split the far normalization between the two copies according to
the number of their negative legs. The last coefficient of the
resulting triangular sum is one before the common prefactor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Collision.Ring (factor factor_mul factor_pos)

theorem sum_sub (Δ : ℝ) (a b c : ℕ → ℝ) (k : ℕ) :
    sum Δ (fun j => a j - b j) c k = sum Δ a c k - sum Δ b c k := by
  simp only [sum, mul_sub, sub_mul, Finset.sum_sub_distrib, sub_div]

theorem sum_const_mul (Δ t : ℝ) (a c : ℕ → ℝ) (k : ℕ) :
    sum Δ (fun j => t * a j) c k = t * sum Δ a c k := by
  simp only [sum, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_succ (Δ : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    sum Δ a b k = factor Δ 2 ^ (k+1) *
      ((∑ j ∈ Finset.range k, (k.choose j : ℝ) * ((k+1).choose (j+1) : ℝ) *
        a j * b (k-j)) + a k * b 0) / 2^(k+(k+1)) := by
  simp [sum, Finset.sum_range_succ]

theorem factor_half (Δ : ℝ) {R : ℝ} (hR : 0 < R) :
    factor Δ (R/2) = factor Δ R / factor Δ 2 := by
  rw [eq_div_iff (factor_pos Δ (by norm_num : (0:ℝ) < 2)).ne',
    ← factor_mul Δ (half_pos hR) (by norm_num), div_mul_cancel₀ R (by norm_num)]

theorem sum_normalize (Δ : ℝ) {R : ℝ} (hR : 0 < R) (a b : ℕ → ℝ) (k : ℕ) :
    ((∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * ((k+1).choose (j+1) : ℝ) *
      a j * b (k-j)) / 2^(k+(k+1))) / factor Δ (R/2) ^ (k+1) =
        sum Δ (fun j => a j / factor Δ R ^ (j+1)) (fun j => b j / factor Δ R ^ j) k := by
  simp only [sum, factor_half Δ hR, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have he : factor Δ R ^ (k+1) = factor Δ R ^ (j+1) * factor Δ R ^ (k-j) := by
    rw [← pow_add, show j+1+(k-j) = k+1 by omega]
  rw [div_pow, he]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
