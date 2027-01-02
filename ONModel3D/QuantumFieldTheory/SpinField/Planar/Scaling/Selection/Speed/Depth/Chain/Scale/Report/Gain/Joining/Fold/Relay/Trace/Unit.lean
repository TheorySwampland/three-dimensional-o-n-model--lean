module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Restore
import Mathlib.Tactic.Positivity

/-! Restore the unit radius only on the final report. Exterior tests contract to the smaller radius without a second loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ] {V : Finset Site}
    {Q : Model (↥V → A)} {P : Panel (↥V → A)}
    {S : System (↥V → A) κ} {d : Fee κ} {i j m n k : ℕ}
    {r w c e z c' e' z' B R M : ℝ}
    {X Y : (↥V → A) → Direction}

attribute [local instance] Panel.finite

open Real (exp)
variable {σ : ℝ}

theorem Output.unit (h : Output Q P k (Arm.test σ k j) w X c e z) (hw : 0 ≤ w) (hσ : 0 < σ) :
    Output Q P k 1 w X (exp (σ*j)*c) (exp (σ*j)*e) (exp (σ*j)*z) := by
  obtain ⟨f,hf,hm⟩ := h
  have he := (Real.exp_pos (σ*j)).le
  refine ⟨f,⟨Positive.restore_pair hσ hf.link,fun y => (Expense.restore hσ k j _).trans
    (mul_le_mul_of_nonneg_left (hf.bound y) he)⟩,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm he)
  rw [mul_left_comm (exp (σ*j))]
  apply mul_le_mul_of_nonneg_left _ hw
  simp only [Scalar.Charge.mass,Scalar.Charge.mean,mul_sum]
  refine sum_le_sum fun o _ => ?_
  rw [mul_left_comm (exp (σ*j))]
  exact mul_le_mul_of_nonneg_left (Expense.restore hσ k j _) (P.charge.positive o)

theorem column {v : Direction} (hσ : 0 < σ) (j : ℕ) (h : ∀ i ≤ k, |coeff i v| ≤ M) :
    testNorm k (Arm.test σ k j) v ≤ (k+1:ℝ)*M := by
  refine (norm_scale (Real.exp_pos _).le (TreeJet.test_le hσ k j) k v).trans ?_
  rw [testNorm,radius_eq,abs_one]
  refine (sum_le_card_nsmul _ _ M ?_).trans_eq ?_
  · intro i hi
    rw [one_pow,mul_one,realNorm_eq]
    exact h i (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace
end
