module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer.Variable

/-! Compare both layer costs with one enlarged row budget.
Only the genuinely selected part of the time pays a positive
power of the radius ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open Bridge.Chain.Adaptive (axisStep)

variable {κ C M A G W' U K Y L : ℝ} {t b : ℕ}

theorem budgets (hκ : 0 < κ) (hb : 2 ≤ (b:ℝ)*κ) (hC : 0 ≤ C)
    (hG : 0 ≤ G) (hA : 0 ≤ A) (hu : 1 ≤ U) (hy : 0 ≤ Y)
    (hk : 1 ≤ K) (ht : K^b ≤ (2:ℝ)^t) (hm : M ≤ G * K^2 * Y)
    {H R : ℝ} (hh : 0 ≤ H) (hr : 0 ≤ R) (hw : H ≤ W' * R)
    (hl : U * (A + total κ C * G) * W' ≤ L) :
    total κ C * ((2:ℝ)^t)^(-κ) * M * H ≤ L * Y * R ∧
      U * (A * K^power * Y + total κ C * ((2:ℝ)^t)^(-κ) * M) * H ≤
        L * K^power * Y * R := by
  have ht₀ := hC.trans (cost_le hκ hC)
  have hu₀ := zero_le_one.trans hu
  have hp : 1 ≤ K^power := Real.one_le_rpow hk (by norm_num [power])
  have hp₀ := zero_le_one.trans hp
  have ht' : total κ C * ((2:ℝ)^t)^(-κ) * M ≤ total κ C * G * Y := by
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (discount hκ hb hG hy hk ht hm) ht₀
  constructor
  · have h : total κ C * G ≤ U * (A + total κ C * G) :=
      le_trans (le_add_of_nonneg_left hA) (le_mul_of_one_le_left (by positivity) hu)
    exact (mul_le_mul (ht'.trans (mul_le_mul_of_nonneg_right h hy)) hw hh (by positivity)).trans
      (le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hy) hr))
  have he : A * K^power * Y + total κ C * ((2:ℝ)^t)^(-κ) * M ≤
      (A + total κ C * G) * K^power * Y := by
    rw [add_mul,add_mul]
    exact add_le_add le_rfl (ht'.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hp) hy))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left he hu₀) hw hh (by positivity)).trans
    (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl hp₀) hy) hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer
end
