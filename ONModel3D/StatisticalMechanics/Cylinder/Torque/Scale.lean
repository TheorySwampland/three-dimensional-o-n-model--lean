module

public import ONModel3D.StatisticalMechanics.Cylinder.Torque.Mark
import Mathlib.Tactic

/-! Comparison of the direct estimate with the cost of translating the
rotation. At the averaging length the two bounds agree in order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Torque

open Blocks (coefficient coefficient_pos factor factor_pos)

def scale (β : ℝ) (r : ℕ) : ℝ := 24 * coefficient β r + 12 * factor β

theorem scale_pos (β : ℝ) (r : ℕ) : 0 < scale β r := by
  have := coefficient_pos β r
  have := factor_pos β
  unfold scale
  positivity

theorem small_price {k n : ℝ} (hk : 0 ≤ k) (hn : 0 < n) (hkn : k ≤ n)
    (β : ℝ) (r : ℕ) :
    4 * coefficient β r * k^2 * √k + k^3 * (4 * (coefficient β r / √n)) ≤
      scale β r * k^2 * √k := by
  have ha := coefficient_pos β r
  have ht : k / √n ≤ √k := by
    rw [div_le_iff₀ (by positivity : 0 < √n)]
    calc
      k = √k * √k := (Real.mul_self_sqrt hk).symm
      _ ≤ √k * √n := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkn) (Real.sqrt_nonneg _)
  have hu := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4 * coefficient β r * k^2)
  have hv := mul_nonneg (factor_pos β).le (show 0 ≤ k^2 * √k by positivity)
  have hw := mul_nonneg ha.le (show 0 ≤ k^2 * √k by positivity)
  unfold scale
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [hu, hv, hw]

theorem large_price {n k : ℝ} (hn : 0 < n) (hnk : n ≤ k) (β : ℝ) (r : ℕ) :
    3 * n * (4 * (factor β * k * √k) + k^2 * (2 * (4 * (coefficient β r / √n)))) ≤
      scale β r * k^2 * √n := by
  have hk := hn.trans_le hnk
  have ht : n * √k ≤ k * √n := by
    calc
      n * √k = √n * (√k * √n) := by rw [mul_left_comm, Real.mul_self_sqrt hn.le, mul_comm]
      _ ≤ √k * (√k * √n) := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hnk) (by positivity)
      _ = k * √n := by rw [← mul_assoc, Real.mul_self_sqrt hk.le]
  have hu := mul_le_mul_of_nonneg_left ht (mul_nonneg (factor_pos β).le hk.le)
  have he : n * (√n)⁻¹ = √n := by
    rw [← div_eq_mul_inv, div_eq_iff (by positivity : √n ≠ 0), Real.mul_self_sqrt hn.le]
  have hv := congrArg (fun t => coefficient β r * k^2 * t) he
  unfold scale
  simp only [div_eq_mul_inv]
  linarith only [hu, hv]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Torque
end
