module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Payment.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Absorb the centering and the two changes of exterior prediction into a fifth power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve

open Real

variable {A D δ : ℝ}

def initial (A D : ℝ) := 2*A^2*D

def cost (A : ℝ) := 6*A^5

theorem initial_pos (hA : 1 ≤ A) (hD : 0 < D) : 0 < initial A D := by
  have ha := zero_lt_one.trans_le hA
  unfold initial
  positivity

theorem center_le (hA : 1 ≤ A) (hD : 0 ≤ D) : D + A*D*A ≤ initial A D := by
  have he := le_mul_of_one_le_left hD (one_le_pow₀ hA (n := 2))
  unfold initial
  linarith only [he]

theorem le_cost (hA : 1 ≤ A) : A ≤ cost A := by
  have ha := zero_lt_one.trans_le hA
  exact (le_self_pow₀ hA (by decide : 5 ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem within (hA : 1 ≤ A) (hD : 0 ≤ D) :
    A*initial A D ≤ cost A*D := by
  have ha := zero_le_one.trans hA
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (by decide : 3 ≤ 5)) hD
  unfold cost initial
  linarith only [he,show 0 ≤ A^5*D by positivity]

theorem change_le (hA : 1 ≤ A) (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    A*(A*initial A D)*δ +
      (A*(A*initial A D*δ)*A + A*(A*initial A D*δ)*A) ≤ cost A*D*δ := by
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (by decide : 4 ≤ 5)) hD) hδ
  unfold cost initial
  linarith only [he]

def price (K γ : ℝ) (a M t : ℕ) := K*(1+(M:ℝ))^a*exp (γ*t)

theorem price_one {K γ : ℝ} (hK : 1 ≤ K) (hγ : 0 < γ) (a M t : ℕ) :
    1 ≤ price K γ a M t :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg M))))
    (one_le_exp_iff.mpr (by positivity))

theorem price_mono {K K' γ : ℝ} {a a' : ℕ} (hK : 0 ≤ K) (h : K ≤ K')
    (ha : a ≤ a') (M t : ℕ) : price K γ a M t ≤ price K' γ a' M t :=
  mul_le_mul_of_nonneg_right (mul_le_mul h
    (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg M) : (1:ℝ) ≤ 1+M) ha)
    (by positivity) (hK.trans h)) (exp_pos _).le

theorem loss_le {c c' : ℝ} (hc : 0 < c) (h : c ≤ c') {t n : ℕ} (ht : t ≤ n) :
    exp (-(c' * n)) ≤ exp (-(c * t)) :=
  exp_le_exp.mpr (neg_le_neg (mul_le_mul h (Nat.cast_le.mpr ht) (Nat.cast_nonneg _) (hc.le.trans h)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve
end
