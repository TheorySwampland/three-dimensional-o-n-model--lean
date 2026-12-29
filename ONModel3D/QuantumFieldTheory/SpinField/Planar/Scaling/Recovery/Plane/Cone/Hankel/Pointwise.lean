module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The geometric sum controls a power times its finite difference
uniformly on the unit interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

theorem unit_pow_mul_sub_pow_le {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) (L h : ℕ) :
    y^L*(1-y^h) ≤ (h:ℝ)/(L+1) := by
  have hbase : 0 ≤ 1-y := sub_nonneg.mpr hy₁
  have hh : 1-y^h ≤ (h:ℝ)*(1-y) := by
    rw [← geom_sum_mul_neg y h]
    apply mul_le_mul_of_nonneg_right _ hbase
    calc
      _ ≤ ∑ _ ∈ Finset.range h, (1:ℝ) :=
        Finset.sum_le_sum fun _ _ => pow_le_one₀ hy₀ hy₁
      _ = _ := by simp
  have hL : ((L:ℝ)+1)*y^L*(1-y) ≤ 1 := by
    calc
      _ = (∑ _ ∈ Finset.range (L+1), y^L)*(1-y) := by simp [nsmul_eq_mul]
      _ ≤ (∑ i ∈ Finset.range (L+1), y^i)*(1-y) :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun _ hi =>
          pow_le_pow_of_le_one hy₀ hy₁ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) hbase
      _ = 1-y^(L+1) := geom_sum_mul_neg y (L+1)
      _ ≤ 1 := sub_le_self _ (pow_nonneg hy₀ _)
  have hsmall : y^L*(1-y) ≤ 1/((L:ℝ)+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    convert hL using 1
    ring
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hy₀ _)).trans ?_
  convert mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg h) using 1 <;> ring

theorem signed_difference_pointwise {x : ℝ} (hx : |x| ≤ 1) (L h N k : ℕ) :
    |x^(2*(N*L+k))*(1-x^(2*h))^N| ≤ ((h:ℝ)/(L+1))^N := by
  let y := x^2
  have hy₀ : 0 ≤ y := sq_nonneg x
  have hy₁ : y ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hb : 0 ≤ y^L*(1-y^h) :=
    mul_nonneg (pow_nonneg hy₀ _) (sub_nonneg.mpr (pow_le_one₀ hy₀ hy₁))
  have he : x^(2*(N*L+k))*(1-x^(2*h))^N = (y^L*(1-y^h))^N*y^k := by
    rw [pow_mul x 2 (N*L+k),pow_mul x 2 h]
    change y^(N*L+k)*(1-y^h)^N = _
    rw [pow_add,Nat.mul_comm N L,pow_mul y L N,mul_pow]
    ring
  rw [he,abs_of_nonneg (mul_nonneg (pow_nonneg hb _) (pow_nonneg hy₀ _))]
  exact (mul_le_of_le_one_right (pow_nonneg hb _) (pow_le_one₀ hy₀ hy₁)).trans
    (pow_le_pow_left₀ hb (unit_pow_mul_sub_pow_le hy₀ hy₁ L h) N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end
