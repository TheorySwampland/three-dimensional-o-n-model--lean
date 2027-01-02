module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Form

/-! The number of retained marks is charged once. The error budget does not depend on the later choice of the weight in the Taylor norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired

open Finset Real WordJet
open scoped Classical

variable {ε B G M : ℝ} {j n k : ℕ}

theorem count (hb : 1 ≤ B) (hn : n ≤ j) : B^n ≤ exp (B*j) := by
  rw [mul_comm,Real.exp_natCast_mul]
  exact (pow_le_pow_right₀ hb hn).trans (pow_le_pow_left₀ (zero_le_one.trans hb)
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) j)

theorem packet (he : ε ≤ 1) (hb : 1 ≤ B) (hn : n ≤ j) :
    exp (ε*j)*B^n ≤ exp ((B+3)*j) := by
  refine (mul_le_mul_of_nonneg_left (count hb hn) (exp_pos _).le).trans ?_
  rw [← Real.exp_add,exp_le_exp,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (Nat.cast_nonneg _)

theorem individual (hj : 1 ≤ j) (he : 0 < ε) (he' : ε ≤ 1)
    {A : ℝ} (ha : A ≤ exp ((B+3)*j)) {u : Direction}
    (hu : testNorm k (Arm.test ε k j) u ≤ 5*A*exp (G*j)) :
    testNorm k 1 u ≤ exp (total B G*j) := by
  have h₁ : 5 ≤ exp (5*(j:ℝ)) :=
    (le_trans (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 5) (Nat.one_le_cast.mpr hj))
      (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)
  have h₂ : 5*A ≤ exp (5*j)*exp ((B+3)*j) :=
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 5)).trans
      (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le)
  refine (Expense.restore he k j u).trans ((mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le)) (exp_pos _).le).trans ?_)
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,exp_le_exp,total]
  exact le_trans (le_of_eq (by ring : ε*j + (5*j+(B+3)*j+G*j) = (ε+5+(B+3)+G)*j))
    (mul_le_mul_of_nonneg_right (by linarith only [he']) (Nat.cast_nonneg _))

theorem tail (hj : 1 ≤ j) (he : ε ≤ 1) (hb : 1 ≤ B) (hn : n ≤ j) (G M : ℝ) :
    exp (ε*j)*(exp (ε*j)*B^n*exp (3*ε*j)*
      (42*exp (G*j)^2*exp (-demand B G M*j))) ≤ exp (-M*j) := by
  have h₁ : 42 ≤ exp (42*(j:ℝ)) :=
    (le_trans (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 42) (Nat.one_le_cast.mpr hj))
      (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)
  have h₀ : 0 ≤ B := zero_le_one.trans hb
  refine le_trans (b := exp (ε*j)*(exp (ε*j)*exp (B*j)*exp (3*ε*j)*
    (exp (42*j)*exp (G*j)^2*exp (-demand B G M*j)))) ?_ ?_
  · gcongr
    exact count hb hn
  rw [← Real.exp_natCast_mul]
  simp only [← Real.exp_add,exp_le_exp,demand]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) j),
    Nat.cast_nonneg (α := ℝ) j]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired
end
