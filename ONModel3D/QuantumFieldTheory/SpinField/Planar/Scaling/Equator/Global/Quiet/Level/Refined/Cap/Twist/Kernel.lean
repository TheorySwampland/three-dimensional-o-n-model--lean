module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Gaussian
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Translation of the real integration variable gives an entire
kernel without real or imaginary projections. Keep a Gaussian of
quarter width for domination of the moving test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

open Complex MeasureTheory

def kernel (z w : ℂ) := exp (-(w-z)^2)

theorem kernel_size (z w : ℂ) :
    ‖kernel z w‖ = Real.exp ((w.im - z.im)^2 - (w.re - z.re)^2) := by
  rw [kernel,norm_exp]
  congr 1
  simp [pow_two]

theorem kernel_bound (z w : ℂ) :
    ‖kernel z w‖ ≤ Real.exp (2*w.im^2 + 2*‖z‖^2 - w.re^2/2) := by
  rw [kernel_size,Real.exp_le_exp]
  have he := normSq_eq_norm_sq z
  rw [normSq_apply] at he
  nlinarith only [he,sq_nonneg (w.im + z.im),sq_nonneg (w.re - 2*z.re),sq_nonneg z.re]

theorem test_eq (a : ℝ → ℂ) {n : ℕ} (hn : 0 < n) (z : ℂ) :
    test a n z = ∫ x : ℝ, kernel (n*z) x * a (x/n) := by
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← integral_add_left_eq_self (fun x : ℝ => kernel (n*z) x * a (x/n)) (n*z.re)]
  unfold test
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  rw [add_div,mul_div_cancel_left₀ _ hn']
  congr 1
  unfold wave kernel
  push_cast
  have he := re_add_im z
  rw [show (↑u : ℂ) - n*z.im*I = n*z.re + ↑u - n*z by
    conv => rhs; rhs; rhs; rw [← he]
    ring]

theorem dominate {a : ℝ → ℂ} {B : ℝ} (hp : 0 ≤ B)
    (hb : ∀ t, ‖a t‖ ≤ Real.exp (B * (1 + |t|))) {n : ℕ} (hn : 0 < n)
    (x : ℝ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖kernel z x * a (x/n)‖ ≤ Real.exp (-(1/4)*x^2) * Real.exp (2*R^2 + B + B^2) := by
  have hl : |x/(n:ℝ)| ≤ |x| := by
    rw [abs_div,show |(n:ℝ)| = n by simp]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast hn)
  rw [norm_mul]
  refine (mul_le_mul (kernel_bound z x) (hb _) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,ofReal_im,ofReal_re]
  nlinarith only [sq_le_sq₀ (norm_nonneg z) ((norm_nonneg z).trans hz) |>.mpr hz,
    mul_le_mul_of_nonneg_left hl hp,sq_abs x,sq_nonneg (|x| - 2*B)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
end
