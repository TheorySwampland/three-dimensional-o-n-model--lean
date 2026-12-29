module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The positive time allowance bounds the length of the logarithmic
window by a sublinear power of the mesh time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed

open Asymptotics Filter
open scoped Topology

variable {H : ℝ → ℝ} {ℓ β ξ : ℝ}

theorem Envelope.window_rpow (hH : Envelope H ℓ) (s₀ : ℝ) (hℓ : 0 < ℓ)
    (hβ : 0 < β) (hξ : β < ξ) :
    Meet.window (cost H β s₀ ℓ) =o[atTop] fun n => (time s₀ ℓ n) ^ ξ := by
  let w := cost H β s₀ ℓ
  let t := time s₀ ℓ
  have ht : Tendsto t atTop atTop := tendsto_time s₀ hℓ
  have hw (n : ℕ) : 0 < w n := add_pos_of_nonneg_of_pos (hH.nonneg _) (error_pos _ _)
  have hz : Meet.PositiveScale atTop w := ⟨Eventually.of_forall hw,hH.tendsto_cost s₀ hℓ hβ⟩
  have hmajor : Meet.window w =O[atTop] fun n => 1 + (t n) ^ β := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [hz.large] with n hwindow
    rw [Real.norm_of_nonneg (zero_le_one.trans hwindow)]
    have hlog := Real.log_le_log (error_pos β (t n))
      (le_add_of_nonneg_left (hH.nonneg (t n)) : error β (t n) ≤ w n)
    rw [show Real.log (error β (t n)) = -(t n ^ β) by rw [error, Real.log_exp]] at hlog
    simpa only [Meet.window, w, cost, t, sub_neg_eq_add] using sub_le_sub_left hlog (1 : ℝ)
  have hp : (fun x : ℝ => x ^ β) =o[atTop] fun x => x ^ ξ := by
    apply isLittleO_of_tendsto'
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx hzero
      exact ((Real.rpow_pos_of_pos hx ξ).ne' hzero).elim
    refine (tendsto_rpow_neg_atTop (sub_pos.mpr hξ)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change x ^ (-(ξ-β)) = x ^ β / x ^ ξ
    rw [neg_sub, Real.rpow_sub hx]
  have hone : (fun _ : ℝ => (1 : ℝ)) =o[atTop] fun x => x ^ ξ :=
    (isLittleO_const_left_of_ne one_ne_zero).mpr (by
      simpa only [Real.norm_eq_abs, Function.comp_def] using
        tendsto_abs_atTop_atTop.comp (tendsto_rpow_atTop (hβ.trans hξ)))
  exact hmajor.trans_isLittleO ((hone.add hp).comp_tendsto ht)

theorem Envelope.window_nat (hH : Envelope H ℓ) (s₀ : ℝ) (hℓ : 0 < ℓ)
    (hβ : 0 < β) (hb : β < 1) :
    Meet.window (cost H β s₀ ℓ) =o[atTop] fun n : ℕ => (n : ℝ) := by
  have hc := (isLittleO_const_id_atTop s₀).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : time s₀ ℓ =O[atTop] fun n : ℕ => (n : ℝ) :=
    hc.isBigO.add (isBigO_const_mul_self ℓ (fun n : ℕ => (n : ℝ)) atTop)
  have hw := hH.window_rpow s₀ hℓ hβ hb
  simp only [Real.rpow_one] at hw
  exact hw.trans_isBigO ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed
end
