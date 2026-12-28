module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cost paid by the susceptibility and both geometric widths
uses a single delay. The strength requested for the two labels can
then vary without changing this part of the estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open Filter NonGaussian Threshold StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side)
open Scaling.Thermal Scaling.Thermal.Length
open Critical (slidingConstant slidingConstant_pos)
open Weak (level)
open Weak.Lower (portion portion_pos allowance allowance_pos)
open Weak.Choose (width)
open Jump (discount)

namespace Delay

variable {l L B : ℕ}

theorem separation (hl : 4 ≤ l) (hB : 6 ≤ B) (L : ℕ) :
    ∃ M : ℕ, width L ≤ M ∧ B ≤ M ∧
      ∀ s t : ℕ, Record l s 0 → 1 ≤ t → M*t ≤ s → separated B L s t := by
  obtain ⟨C,hC,hreg⟩ := regular hl
  let A := 2 * ((L:ℝ)+3)^2 * slidingConstant
  have hA : 0 < A := by have := slidingConstant_pos; unfold A; positivity
  have hp := portion_pos (show 1 ≤ B by omega)
  obtain ⟨N,hN⟩ := exists_nat_gt (A*C / (portion B/8))
  let M := max N (max (width L) B)
  have hw : width L ≤ M := (le_max_left ..).trans (le_max_right ..)
  have hb : B ≤ M := (le_max_right ..).trans (le_max_right ..)
  refine ⟨M,hw,hb,?_⟩
  intro s t h ht hm
  have hts := (Nat.le_mul_of_pos_left t (show 0 < M by omega)).trans hm
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr h.pos
  have hX := positive (β := betaChi) ⟨betaChi_pos,le_rfl⟩ s
  have hx := hreg 0 zero_le_one s h t ht hts
  rw [add_zero,Real.rpow_one] at hx
  have he : A*C ≤ portion B/8 * M :=
    (div_le_iff₀' (by positivity : 0 < portion B/8)).mp
      (hN.le.trans (Nat.cast_le.mpr (le_max_left ..)))
  have hy : A*C*((t:ℝ)/s) ≤ portion B/8 := by
    rw [← mul_div_assoc,div_le_iff₀ hs]
    refine (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)
  change A * X betaChi t ≤ _
  refine (mul_le_mul_of_nonneg_left hx hA.le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hy hX.le

theorem cutoff (M : ℕ) (Q : ℝ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ s j : ℕ, 1 ≤ s → j + d ≤ Nat.log 2 s →
      M * 2^j ≤ s ∧ Q < ((s:ℝ)/↑((2:ℕ)^j))^(1/6:ℝ) := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp hp
  obtain ⟨d,hd,hm,hq⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually_ge_atTop M).and
      (ht.eventually_gt_atTop Q))).exists
  refine ⟨d,hd,?_⟩
  intro s j hs hj
  have hl : (2:ℕ)^d * 2^j ≤ s := by
    rw [mul_comm,← pow_add]
    exact (Nat.pow_le_pow_right (by decide) hj).trans (Nat.pow_log_le_self 2 (by omega))
  refine ⟨(Nat.mul_le_mul_right _ hm).trans hl, hq.trans_le ?_⟩
  have hu : (2:ℝ)^d ≤ (s:ℝ)/↑((2:ℕ)^j) :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hl)
  exact Real.rpow_le_rpow (by positivity) hu (by norm_num)

end Delay

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region
