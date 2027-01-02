module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Account
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Return from the narrower test radius to radius one after comparing the complete products. Both depths retain a common exponential margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly

open Filter Finset Real TreeJet WordJet PowerSeries
open scoped Classical Topology

variable {k n j : ℕ} {H B Z c A σ : ℝ} {t : Cost.Rate k}
    {u v x y z : Direction}
local notation "J" => (j+1:ℕ)
local notation "r" => t.s J

theorem restore (t : Cost.Rate k) {U : Direction} (h : 0 ≤ A)
    (hp : testNorm k (t.s J) U ≤ t.error J * A) :
    testNorm k 1 U ≤ exp (-(4*(t.decay/16))*j) * A := by
  refine (expand U t.low_pos k J).trans ((mul_le_mul_of_nonneg_left hp
    (exp_pos _).le).trans ?_)
  rw [← mul_assoc,Cost.Rate.error,← exp_add]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) h
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_right t.margin (Nat.cast_nonneg (α := ℝ) j),
    mul_nonneg t.low_pos.le (Nat.cast_nonneg (α := ℝ) j),t.margin,t.low_pos]

theorem restore_total (a : Cost.Account t j σ c B Z H A) (hH : 1 ≤ H)
    (hB : 1 ≤ B) (hc : 0 < c)
    (hx : testNorm k r (x-u) ≤ exp (-c*j)*(((k:ℝ)+1)*(2*B))^(n+1))
    (hz : testNorm k r (z-x) ≤ ((k:ℝ)+1)*t.τ J*(2*H)^n)
    (hy : testNorm k r (y-v) ≤ exp (-c*(J:ℝ))*(((k:ℝ)+1)*(2*B))^(n+1))
    (hw : testNorm k r (z-y) ≤ t.error J*(18*H)^(n+1)+t.error J*(18*H)^(n+1)) :
    testNorm k 1 (u-v) ≤ exp (-(4*(t.decay/16))*j)*(5*base k H B)^(n+1) := by
  have h₁ := a.whole.trans (t.fit J)
  have h₂ := (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Nat.cast_le.mpr (Nat.le_succ j)) (neg_nonpos.mpr hc.le))).trans h₁
  have hu : 1 ≤ t.M J := a.late.bounds.size.trans a.late.bounds.room
  have h₃ : ((k:ℝ)+1)*t.τ J ≤ t.error J :=
    (le_mul_of_one_le_right (mul_nonneg (by positivity) (exp_pos _).le)
      (one_le_mul_of_one_le_of_one_le hu hu)).trans
       (a.precise.trans ((div_le_self (exp_pos _).le (by norm_num)).trans (t.fit J)))
  exact restore t (pow_nonneg (zero_le_one.trans (enough _ _ _)) _)
    (total hH hB (exp_pos _).le h₁ h₃ h₂ hx hz hw hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly
end
