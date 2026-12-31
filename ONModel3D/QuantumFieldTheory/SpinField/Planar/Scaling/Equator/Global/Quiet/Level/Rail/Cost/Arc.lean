module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Cost.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Verify the two pressure inequalities using the same output
coefficient. The strong estimate also applies below the threshold
because the short-scale comparison already covers that case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Cost

open Real Set Wing
open Loop.Pressure (Arc radius)

variable {A C m l q w K : ℝ}

theorem outer_bound (hm : 1 ≤ m) (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 0 < l)
    (hq : 0 < q) (hw : w ∈ Ioc (0:ℝ) (1/100)) (hk : constant A C l ≤ K) :
    output A C m l q w ≤ K*loss m*
      ((q/w+w^(11/10:ℝ)/q)*log (exp 1/w)) := by
  let k := 2*128*512*10^6/l
  have hk' : 0 ≤ k := by unfold k; positivity
  have hp := hw.1
  have hu := zero_lt_one.trans_le hm
  have hL : 0 < loss m := rpow_pos_of_pos hu _
  have hlog : 0 ≤ log (exp 1/w) := by
    rw [log_div (exp_pos _).ne' hp.ne',log_exp]
    linarith only [log_nonpos hp.le (hw.2.trans (by norm_num))]
  have h₁ : k*A ≤ K := by
    change k*(1000*A)+560*1000*C ≤ K at hk
    linarith only [hk,mul_nonneg hk' ha,hc]
  have h₂ : 560*32*C ≤ K := by
    change k*(1000*A)+560*1000*C ≤ K at hk
    linarith only [hk,mul_nonneg hk' ha,hc]
  refine (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exterior_loss hm ha hw) hk')
      (show 0 ≤ q/w^2 by positivity))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (interior_loss hm hc hw)
      (by norm_num : (0:ℝ) ≤ 560)) hq.le)).trans ?_
  calc
    _ = (k*A)*(loss m*(q/w)*log (exp 1/w)) +
        (560*32*C)*(loss m*(w^(11/10:ℝ)/q)*log (exp 1/w)) := by field_simp
    _ ≤ K*(loss m*(q/w)*log (exp 1/w)) +
        K*(loss m*(w^(11/10:ℝ)/q)*log (exp 1/w)) :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity))
        (mul_le_mul_of_nonneg_right h₂ (by positivity))
    _ = _ := by ring

theorem inner_bound (hm : 1 ≤ m) (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 0 < l)
    (hq : 0 < q) (hw : 0 < w) (hk : constant A C l ≤ K) :
    output A C m l q w ≤ K*strong m*(q/w^2+1/q) := by
  let k := 2*128*512*10^6/l
  have hk' : 0 ≤ k := by unfold k; positivity
  have hs : 0 < strong m := rpow_pos_of_pos (zero_lt_one.trans_le hm) _
  have h₁ : k*(1000*A) ≤ K := (le_add_of_nonneg_right (by positivity : 0 ≤ 560*1000*C)).trans hk
  have h₂ : 560*1000*C ≤ K := (le_add_of_nonneg_left
    (by positivity : 0 ≤ k*(1000*A))).trans hk
  refine (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_bound hm ha w) hk')
      (show 0 ≤ q/w^2 by positivity))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_bound hm hc (Bridge.short (4*w)))
      (by norm_num : (0:ℝ) ≤ 560)) hq.le)).trans ?_
  calc
    _ = (k*(1000*A))*(strong m*(q/w^2)) + (560*1000*C)*(strong m/q) := by ring
    _ ≤ K*(strong m*(q/w^2)) + K*(strong m/q) :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity))
        (mul_le_mul_of_nonneg_right h₂ (by positivity))
    _ = _ := by ring

theorem arc (hm : 1 ≤ m) (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 0 < l)
    (hq : 0 < q) (hw : radius q ∈ Ioc (0:ℝ) (1/100)) (hk : constant A C l ≤ K) :
    Arc m 1 K q (output A C m l q (radius q)) :=
  ⟨outer_bound hm ha hc hl hq hw hk,fun _ => inner_bound hm ha hc hl hq hw.1 hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Cost
end
