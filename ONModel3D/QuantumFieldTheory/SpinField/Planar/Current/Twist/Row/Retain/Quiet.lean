module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet.Estimate
import Mathlib.Tactic.Linarith

/-! Critical retention on the selected records supplies the long
interval estimate for small fourth deficits. Only the dyadic
ordinary histories and the prices at the critical state are used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet

open NonGaussian
open NonGaussian.Threshold (boxSum_pos free_at_chi)
open Scaling.Thermal.Length (X)

variable {l : ℕ} {α H C : ℝ}

theorem of_regular (hl : 4 ≤ l) (hC : ∀ n : ℕ, Region.price l (2^n) ≤ C)
    (hα : 0 < α) (hα' : α < 1/8) (hH : 1 ≤ H)
    (hu : ∀ j : ℕ, Charge.Regular (X betaChi) (1+α) H (2^j)) : Quiet :=
  of_retention hl hC hα hα' hH hu fun _ h =>
    h.estimate (half_pos hα) (by linarith only [hα']) (by norm_num) (by norm_num)

/-- Any positive improvement over linear growth suffices. -/
theorem of_superlinear (hl : 4 ≤ l) (hC : ∀ s : ℕ, 1 ≤ s → Region.price l s ≤ C)
    (hα : 0 < α) (hH : 0 < H)
    (hu : ∀ s : ℕ, 1 ≤ s → Charge.Regular (X betaChi) (1+α) H s) : Quiet := by
  let a := min α (1/16)
  have ha : 0 < a := lt_min hα (by norm_num)
  have ha' : a < 1/8 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  refine of_regular hl (fun _ => hC _ (one_le_pow₀ one_le_two)) ha ha' (le_max_left 1 H) ?_
  intro j r hr hrj
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hq := Real.rpow_le_rpow_of_exponent_ge
    (by positivity : 0 < (r:ℝ) / (↑(2^j:ℕ):ℝ))
    ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr hrj))
    (show 1+a ≤ 1+α from add_le_add le_rfl (min_le_left ..))
  exact (hu _ (hr.trans hrj) _ hr hrj).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_max_right ..) hq (by positivity) (hH.le.trans (le_max_right ..)))
    (boxSum_pos free_at_chi _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet
