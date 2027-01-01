module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bookkeep the scalar loss per degree. Three shares of the growth exponent
pay for two operator factors and the inherited approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Real Meet.Green

variable {γ B C : ℝ} {i R N k a b : ℕ}

def bill (B : ℝ) (a : ℕ) (γ : ℝ) (R N : ℕ) := B*(1+N)^a*exp (γ*R)

theorem bill_le (hB : 0 ≤ B) (hγ : 0 ≤ γ) (a R N : ℕ) : B ≤ bill B a γ R N := by
  have hh : 1 ≤ (1+(N:ℝ))^a := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have ht := Real.one_le_exp_iff.mpr (mul_nonneg hγ (Nat.cast_nonneg R))
  exact (le_mul_of_one_le_right hB hh).trans (le_mul_of_one_le_right (by positivity) ht)

theorem one_bill (hB : 1 ≤ B) (hγ : 0 ≤ γ) (a R N : ℕ) : 1 ≤ bill B a γ R N :=
  hB.trans (bill_le (zero_le_one.trans hB) hγ a R N)

theorem bill_eq (B C γ : ℝ) (N R k a b : ℕ) :
    factor N k (bill B a (γ/3) R N) * bill C b (γ/3) R N =
      bill (3*(1+k)*B^2*C) (2 + a*2 + b) γ R N := by
  unfold factor bill
  rw [pow_add,pow_add,pow_mul]
  have he : exp (γ*R) = exp (γ/3*R)^2 * exp (γ/3*R) := by
    rw [sq,← exp_add,← exp_add]
    congr 1
    ring
  rw [he]
  ring

theorem bill_discount (hi : i < 2*R) (hγ : 0 ≤ γ) (hB : 0 ≤ B)
    (hC : B ≤ C) (a N : ℕ) :
    B * discount γ ((i:ℤ)-R) * (1+N)^a ≤ bill C a γ R N := by
  rw [mul_right_comm,bill]
  have hi' : (((i:ℤ)-R).natAbs : ℝ) ≤ R :=
    Nat.cast_le.mpr (by omega)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity))
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi' hγ)) (exp_pos _).le
    (mul_nonneg (hB.trans hC) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
