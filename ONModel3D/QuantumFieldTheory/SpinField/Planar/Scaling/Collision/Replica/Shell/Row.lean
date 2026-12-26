module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Shell.Gauge

/-! The gauge is constant on each shell. Sum the original row on a
shell first, then apply the ordered product estimate to the resulting
scalar sum. Reversing the order gives the other orientation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Shell

open NonGaussian.Bridge

variable {K : Type*} {I E : Type} [Fintype K] [LinearOrder K] [Fintype I] [Fintype E]
    {g : Graph I E} {m : K → ℝ} {T η c : ℝ} {a r w : I → ℝ}

theorem row (k : I → K) (hm : 0 ≤ m) (hs : ∀ j, m j ≤ 1/8) (hT : ∑ j, m j ≤ T)
    (hη : 0 ≤ η) (he : η * T * Real.exp (8 * T) ≤ 1/4) (ha : ∀ i, 0 < a i)
    (hpart : ∀ i j, ∑ x ∈ Finset.univ.filter (fun x => k x = j),
      response g 1 i x * r x * a x ≤ ((if k i ≤ j then 1 else η) * m j) * a i) :
    Chain.Row g r (fun i => a i * boost m (k i)) (1/2) := by
  intro i
  dsimp only
  rw [← Finset.sum_fiberwise Finset.univ k]
  calc
    _ ≤ ∑ j, ((if k i ≤ j then 1 else η) * m j) * boost m j * a i := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_right_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hpart i j)
        (zero_le_one.trans (one_le_boost hm j)))
      rw [Finset.sum_mul]
      refine le_of_eq (Finset.sum_congr rfl fun x hx => ?_)
      rw [(Finset.mem_filter.mp hx).2, ← mul_assoc]
    _ = (∑ j, ((if k i ≤ j then 1 else η) * m j) * boost m j) * a i :=
      (Finset.sum_mul ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right (sum_boost_le hm hs hT hη he (k i))
      (ha i).le).trans_eq (by ac_rfl)

/-- A second nonnegative field can use the full range of the gauge. -/
theorem row_boost (k : I → K) (hm : 0 ≤ m) (hT : ∑ j, m j ≤ T)
    (ha : ∀ i, 0 < a i) (hw : 0 ≤ w) (hc : 0 ≤ c) (h₀ : Chain.Row g w a c) :
    Chain.Row g w (fun i => a i * boost m (k i)) (Real.exp (8 * T) * c) := by
  intro i
  calc
    _ ≤ ∑ x, response g 1 i x * w x * a x * Real.exp (8 * T) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (boost_le hm hT (k x))
        (mul_nonneg (mul_nonneg (response_nonneg ..) (hw x)) (ha x).le)
    _ ≤ c * a i * Real.exp (8 * T) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h₀ i) (Real.exp_pos _).le
    _ = Real.exp (8 * T) * c * a i := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (ha i).le (one_le_boost hm (k i)))
      (mul_nonneg (Real.exp_pos _).le hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Shell
