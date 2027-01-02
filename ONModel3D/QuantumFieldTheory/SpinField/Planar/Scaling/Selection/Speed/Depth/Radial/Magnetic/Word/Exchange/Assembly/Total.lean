module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Reference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Collect the two truncations, the signed forward test and the two common-ring comparisons. A single fixed base suffices for every word length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly

open Filter Finset Real TreeJet WordJet PowerSeries
open WordJet.Refine (triangle)
open scoped Classical Topology

variable {k n j : ℕ} {H B r E : ℝ} {u v x y z : Direction}

theorem expand (v : Direction) (ha : 0 < r) (k j : ℕ) :
    testNorm k 1 v ≤ exp (r*j)*testNorm k (Arm.test r k j) v := by
  have hk : (k:ℝ)*(r/((k:ℝ)+1)) ≤ r := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [ha]
  simp only [testNorm,radius_eq,abs_one,one_pow,mul_one,abs_of_pos
    (show 0 < Arm.test r k j from exp_pos _),mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hh : (i:ℝ) ≤ k := Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))
  have hu := (mul_le_mul_of_nonneg_right hh
    (show 0 ≤ r/((k:ℝ)+1) by positivity)).trans hk
  rw [mul_left_comm]
  refine le_mul_of_one_le_right (apply_nonneg ..) ?_
  rw [Arm.test,← exp_natCast_mul,← exp_add,one_le_exp_iff]
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) j)]

def base (k : ℕ) (H B : ℝ) := max 1 (max (18*H) (((k:ℝ)+1)*(2*B)))

theorem enough (k : ℕ) (H B : ℝ) : 1 ≤ 5*base k H B :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left ..)

theorem total (hH : 1 ≤ H) (hB : 1 ≤ B) (hE : 0 ≤ E)
    {e₀ e₁ e₂ : ℝ} (h₀ : e₀ ≤ E) (h₁ : e₁ ≤ E) (h₂ : e₂ ≤ E)
    (hx : testNorm k r (x-u) ≤ e₀*(((k:ℝ)+1)*(2*B))^(n+1))
    (hz : testNorm k r (z-x) ≤ e₁*(2*H)^n)
    (hc : testNorm k r (z-y) ≤ E*(18*H)^(n+1) + E*(18*H)^(n+1))
    (hy : testNorm k r (y-v) ≤ e₂*(((k:ℝ)+1)*(2*B))^(n+1)) :
    testNorm k r (u-v) ≤ E*(5*base k H B)^(n+1) := by
  let p := base k H B
  have hp : 1 ≤ p := le_max_left ..
  have h : 18*H ≤ p := (le_max_left ..).trans (le_max_right ..)
  have hb : ((k:ℝ)+1)*(2*B) ≤ p := (le_max_right ..).trans (le_max_right ..)
  have hh : 2*H ≤ p := le_trans (by linarith only [hH] : 2*H ≤ 18*H) h
  have ha := pow_le_pow_left₀ (by positivity) hb (n+1)
  have hd := pow_le_pow_left₀ (by positivity) h (n+1)
  have hf := (pow_le_pow_left₀ (by positivity) hh n).trans
    (pow_le_pow_right₀ hp (Nat.le_succ _))
  rw [← neg_sub,map_neg_eq_map] at hx hz
  have hw := (triangle ..).trans (add_le_add hx ((triangle ..).trans
    (add_le_add hz ((triangle ..).trans (add_le_add hc hy)))))
  rw [mul_pow]
  have hu : (5:ℝ) ≤ 5^(n+1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _)
  have h₃ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hu (pow_nonneg (zero_le_one.trans hp) (n+1))) hE
  change testNorm k r (u-v) ≤ E*(5^(n+1)*p^(n+1))
  have h₄ := mul_le_mul h₀ ha (by positivity) hE
  have h₅ := mul_le_mul h₁ hf (by positivity) hE
  have h₆ := mul_le_mul h₂ ha (by positivity) hE
  have h₇ := mul_le_mul_of_nonneg_left hd hE
  exact hw.trans ((add_le_add h₄ (add_le_add h₅ (add_le_add (add_le_add h₇ h₇) h₆))).trans
    ((show E*p^(n+1)+(E*p^(n+1)+(E*p^(n+1)+E*p^(n+1)+E*p^(n+1))) =
        E*(5*p^(n+1)) by ring).trans_le h₃))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly
end
