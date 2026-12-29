module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Step.Log
public import UniqueCFT.Geometry.Polygon.Support
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Matching the increment of the horizontal side under dilation.
The eighth power of the opening pays for the whole quadratic error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Real Set
open UniqueCFT.Geometry.Polygon

variable {n : ℕ} {v : ℝ}

private theorem size_control (hn : 2 ≤ n) (hv' : v ≤ (turn n)^8) :
    n*v ≤ 4 * (turn n)^7 := by
  refine (mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg n)).trans ?_
  rw [pow_succ (turn n) 7,mul_comm _ (turn n),← mul_assoc,
    turn_mul (by omega : 0 < n)]
  exact mul_le_mul_of_nonneg_right pi_lt_four.le (pow_nonneg (turn_half hn).1.le _)

theorem geometry (hn : 2 ≤ n) (hb : turn n ≤ 1/4) (hv : 0 < v) (hv' : v ≤ (turn n)^8)
    (t : ℝ) :
    let q := exp t
    let r := exp (t + retreat n)
    let m := side n q r
    0 < r ∧ r < q ∧ 0 < m ∧ m ≤ r ∧
      side n (exp (t + advance n v)) r = m + v*q ∧
      (n:ℝ)*v*q^2 ≤ 4*(turn n)^3*m^2 := by
  intro q r m
  let b := turn n
  let a := 2*tan (b/2)
  have hp : 0 < b := (turn_half hn).1
  have hq : 0 < q := exp_pos t
  have ha : 0 < a := hp.trans_le (speed hn hb).1
  have hx : r = q * (1-b) := by
    unfold r retreat
    rw [exp_add,exp_log (by linarith only [hb])]
  have hr : 0 < r := exp_pos _
  have hl : q-r = b*q := by rw [hx]; ring
  have he : m = a * (b*q) := by unfold m side; rw [hl]
  have hm : 0 < m := he.symm ▸ mul_pos ha (mul_pos hp hq)
  have hy : b^2*q ≤ m := by
    rw [he,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_right (speed hn hb).1 (mul_pos hp hq).le
  refine ⟨hr,sub_pos.mp (hl.symm ▸ mul_pos hp hq),hm,?_,?_,?_⟩
  · have ha' : a ≤ 1 := by linarith only [(tan_bounds hn).2,hb]
    rw [he,hx]
    refine (mul_le_of_le_one_left (mul_pos hp hq).le ha').trans ?_
    rw [mul_comm b q]
    exact mul_le_mul_of_nonneg_left (by linarith only [hb]) hq.le
  · have ht : exp (t + advance n v) = q * (1 + v/a) := by
      rw [exp_add,advance,exp_log (by change 0 < 1+v/a; positivity)]
    rw [ht,he,side]
    change a * (q * (1+v/a) - r) = _
    field_simp
    linarith only [congrArg (fun x : ℝ => a*x) hl]
  refine (mul_le_mul_of_nonneg_right (size_control hn hv') (sq_nonneg q)).trans ?_
  have hc := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hy 2) (show 0 ≤ 4*b^3 by positivity)
  exact le_trans (le_of_eq (by unfold b;ring)) hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
