module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Shift

/-!
# The exponential fixes primaries and is injective on every level
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Shift

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {T X Y Z : Module.End ℝ W} {x : W} {m n : ℕ}

theorem exp_commutes (h : Nil T) (x : W) : exp h (T x) = T (exp h x) := by
  obtain ⟨n,hn⟩ := h x
  have he (j : ℕ) : (T^j) (T x) = T ((T^j) x) := by
    rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← pow_succ,← pow_succ']
  have hx : (T^n) (T x) = 0 := by rw [he,hn,map_zero]
  rw [exp_eq h hx,exp_eq h hn]
  simp only [trunc,LinearMap.sum_apply,term,LinearMap.smul_apply,he,map_sum,map_smul]

theorem exp_zero (h : Nil T) (he : exp h x = 0) : x = 0 := by
  obtain ⟨n,hn⟩ := h x
  induction n generalizing x with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at hn
    have hx := ih (show exp h (T x) = 0 by rw [exp_commutes,he,map_zero]) hn
    rwa [exp_fixed h hx] at he

theorem exp_injective (h : Nil T) : Function.Injective (exp h) := by
  intro x y he
  exact sub_eq_zero.mp (exp_zero h (by rw [map_sub,he,sub_self]))


end Shift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
