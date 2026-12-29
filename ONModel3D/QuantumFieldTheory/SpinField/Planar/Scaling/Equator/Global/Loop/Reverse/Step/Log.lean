module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Step.Parameter
public import UniqueCFT.Geometry.Polygon.Support
public import UniqueCFT.Selection.PotentialFillet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Keep the relative loss in the log step of order one opening.
Both translations stay in the time interval used for testing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Real Set
open UniqueCFT.Geometry.Polygon

variable {n : ℕ} {v : ℝ}

open UniqueCFT.Selection.WingMotion

theorem speed (hn : 2 ≤ n) (hb : turn n ≤ 1/4) :
    turn n ≤ 2*tan (turn n/2) ∧ 2*tan (turn n/2) ≤ (1+turn n)*turn n := by
  have hp := (turn_half hn).1
  have ha := tangentFactor_bounds (β := turn n) ⟨hp,by linarith only [hb]⟩
  exact ⟨(one_le_div hp).mp ha.1,(div_le_iff₀ hp).mp ha.2⟩

private theorem secant_log {a : ℝ} (ha : 0 < a) (hv : 0 < v) :
    0 < log (1+v/a) ∧ a * log (1+v/a) ≤ v ∧ v ≤ (a+v) * log (1+v/a) := by
  have hh : 1 < 1+v/a := lt_add_of_pos_right _ (div_pos hv ha)
  have hp := zero_lt_one.trans hh
  refine ⟨log_pos hh,?_,?_⟩
  · have he := log_le_sub_one_of_pos hp
    rw [add_sub_cancel_left] at he
    rw [mul_comm]
    exact (le_div_iff₀ ha).mp he
  have he := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv,show (1+v/a)⁻¹ = a/(a+v) by field_simp] at he
  have hm := mul_le_mul_of_nonneg_left he (add_pos ha hv).le
  rw [mul_sub,mul_div_cancel₀ _ (add_pos ha hv).ne'] at hm
  linarith only [hm]

private theorem retreat_le (hn : 2 ≤ n) (hb : turn n ≤ 1/4) :
    |retreat n| ≤ 2*turn n := by
  have hp := (turn_half hn).1
  have hx : 0 < 1-turn n := by linarith only [hb]
  rw [retreat,abs_of_nonpos (log_nonpos hx.le (sub_le_self _ hp.le))]
  have he := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at he
  refine he.trans ?_
  rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hx]
  nlinarith only [mul_le_mul_of_nonneg_left hb hp.le,hp]

theorem step (hn : 2 ≤ n) (hb : turn n ≤ 1/4) (hv : 0 < v) (hv' : v ≤ (turn n)^8) :
    let b := turn n
    let c := retreat n
    let l := advance n v
    0 < l ∧ l ≤ b ∧ |c| ≤ 2*b ∧ |c| + l ≤ 1 ∧
      π*l ≤ n*v ∧ n*v - π*l ≤ (n*v)*(2*b) := by
  intro b c l
  have hp : 0 < b := (turn_half hn).1
  have ht := speed hn hb
  obtain ⟨hl,hu,hd⟩ := secant_log (hp.trans_le ht.1) hv
  have hs : v ≤ b^2 :=
    hv'.trans (pow_le_pow_of_le_one hp.le (by linarith only [hb] : b ≤ 1) (by norm_num))
  have hm : b*l ≤ v := (mul_le_mul_of_nonneg_right ht.1 hl.le).trans hu
  have hh : l ≤ b := le_of_mul_le_mul_left ((hm.trans hs).trans_eq (sq b)) hp
  have hc := retreat_le hn hb
  refine ⟨hl,hh,hc,by linarith only [hc,hh,hb],?_,?_⟩
  · rw [← turn_mul (by omega : 0 < n),mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
  have he : (1-2*b)*(2*tan (b/2) + v) ≤ b := by
    refine (mul_le_mul_of_nonneg_left (add_le_add ht.2 hs)
      (by linarith only [hb] : 0 ≤ 1-2*b)).trans ?_
    linarith only [show 0 ≤ b^3 by positivity]
  have hf : (1-2*b)*v ≤ b*l := by
    refine (mul_le_mul_of_nonneg_left hd (by linarith only [hb] : 0 ≤ 1-2*b)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he hl.le
  rw [← turn_mul (by omega : 0 < n)]
  linarith only [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
