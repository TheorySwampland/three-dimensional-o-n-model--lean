module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Truncate.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pay the two exponential errors at the slower of their spatial rates. A single
lower bound on the outer radius suffices for the local projection cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Truncate

open Real

variable {P M L : ℕ}

theorem clearance (hL : 2*P+1 ≤ L) (hM : 2*P ≤ M) : P*(1+M/L) ≤ M := by
  have h₁ := (Nat.mul_le_mul_right (M/L) (by omega : 2*P ≤ L)).trans (Nat.mul_div_le M L)
  rw [Nat.mul_assoc] at h₁
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem absorb {B C H γ c d : ℝ} (hB : 0 < B) (hC : 0 < C) (hH : 0 < H)
    (a b M t : ℕ) :
    B*exp (γ/2*t)*(1+M)^a *
        (C*(1+M)^b*H*exp (γ/2*t-d*M) + exp (-(c*M))*(C*(1+M)^b*H*exp (γ/2*t))) ≤
      (2*B*C)*(1+M)^(a+b)*H*exp (γ*t-min c d*M) := by
  let x := C*(1+(M:ℝ))^b*H*exp (γ/2*t)
  have hx : 0 < x := by unfold x; positivity
  have h₀ (e : ℝ) (he : min c d ≤ e) : exp (-(e*M)) ≤ exp (-(min c d*M)) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg M)))
  rw [sub_eq_add_neg,exp_add,← mul_assoc (C*(1+(M:ℝ))^b*H)]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (h₀ d (min_le_right ..)) hx.le)
    (mul_le_mul_of_nonneg_right (h₀ c (min_le_left ..)) hx.le)) (by positivity)).trans_eq ?_
  rw [sub_eq_add_neg,exp_add,show exp (γ*t) = exp (γ/2*t)*exp (γ/2*t) by
    rw [← exp_add]; congr 1; ring,pow_add]
  unfold x
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Truncate
end
