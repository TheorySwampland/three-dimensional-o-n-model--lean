module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Even at the finest retained level, the two enlarged cutting
windows fit within the available angular shoulders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Series

open Set Real

def tolerance (B : ℕ) := 1 / (4*((B:ℝ)+2))

variable {h β : ℝ} {k j B : ℕ}

theorem tolerance_pos (B : ℕ) : 0 < tolerance B := by unfold tolerance; positivity

theorem lower (hh : h ∈ Ioc (0:ℝ) (1/16)) (hk : h^B/2 ≤ 2*π/(2:ℝ)^k) (hj : j ≤ k) :
    h^(B+2) ≤ h/(2:ℝ)^j := by
  have hp := hh.1
  have hl := hk.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj))
  have h₁ : h^B * (2:ℝ)^j ≤ 16 := by
    field_simp at hl
    linarith only [hl,pi_lt_four]
  rw [pow_add,le_div_iff₀ (by positivity)]
  have hs := mul_le_mul h₁ hh.2 hp.le (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hs hp.le]

theorem root (hh : h ∈ Ioc (0:ℝ) 1) (hb : h^(B+2) ≤ β) :
    √h ≤ β ^ (2*tolerance B) := by
  have ht := tolerance_pos B
  refine le_trans ?_ (rpow_le_rpow (pow_pos hh.1 (B+2)).le hb (by positivity :
    0 ≤ 2*tolerance B))
  rw [← rpow_natCast_mul hh.1.le,sqrt_eq_rpow]
  refine le_of_eq (congrArg (fun t : ℝ => h^t) ?_)
  rw [tolerance]
  push_cast
  field_simp
  ring

theorem shoulder (hh : h ∈ Ioc (0:ℝ) (1/16)) (hk : h^B/2 ≤ 2*π/(2:ℝ)^k)
    (hj : j ≤ k) {a : ℝ} (ha : 1-2*tolerance B ≤ a) :
    (h/(2:ℝ)^j)^a ≤ √h/(2:ℝ)^j := by
  have hp := hh.1
  have ht : h ∈ Ioc (0:ℝ) 1 := ⟨hp,by linarith only [hh.2]⟩
  have ho : 0 < h/(2:ℝ)^j := by positivity
  have hu := (div_le_self hp.le (show 1 ≤ (2:ℝ)^j from one_le_pow₀ (by norm_num))).trans ht.2
  have hl := root ht (lower hh hk hj)
  refine (rpow_le_rpow_of_exponent_ge ho hu ha).trans ?_
  rw [rpow_sub ho,rpow_one]
  refine (div_le_div_of_nonneg_left ho.le (sqrt_pos_of_pos hp) hl).trans (le_of_eq ?_)
  field_simp
  rw [sq_sqrt hp.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Series
end
