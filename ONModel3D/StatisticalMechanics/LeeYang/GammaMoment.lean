module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! The positive Gamma weight and its polynomial moments for the
single-site approximation, continuity/cone-source.md, lines 48–67. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MeasureTheory Polynomial Set

def gammaWeight (ν x : ℝ) : ℝ := Real.exp (-x) * x ^ (ν - 1)

theorem gammaWeight_pos (ν x : ℝ) (hx : 0 < x) : 0 < gammaWeight ν x :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx _)

variable {ν : ℝ}

theorem gammaWeight_mul_pow (ν : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    gammaWeight ν x * x ^ j = gammaWeight (ν + j) x := by
  rw [gammaWeight, gammaWeight, mul_assoc, ← Real.rpow_add_natCast hx.ne',
    sub_add_eq_add_sub]

theorem integrableOn_gammaWeight_pow (hν : 0 < ν) (j : ℕ) :
    IntegrableOn (fun x => gammaWeight ν x * x ^ j) (Ioi 0) := by
  refine (Real.GammaIntegral_convergent (add_pos_of_pos_of_nonneg hν (Nat.cast_nonneg j))).congr_fun
    (fun x hx => ?_) measurableSet_Ioi
  exact (gammaWeight_mul_pow ν j hx).symm

theorem integrableOn_gammaWeight_mul (hν : 0 < ν) (P : ℝ[X]) :
    IntegrableOn (fun x => gammaWeight ν x * P.eval x) (Ioi 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [eval_add, mul_add]
    exact hP.add hQ
  | monomial n c =>
    simp only [eval_monomial, mul_left_comm (gammaWeight ν _) c]
    exact (integrableOn_gammaWeight_pow hν n).const_mul c

theorem integral_gammaWeight_pow (hν : 0 < ν) (j : ℕ) :
    (∫ x in Ioi (0 : ℝ), gammaWeight ν x * x ^ j) = Real.Gamma (ν + j) := by
  rw [Real.Gamma_eq_integral (add_pos_of_pos_of_nonneg hν (Nat.cast_nonneg j))]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hx => gammaWeight_mul_pow ν j hx

theorem Gamma_add_nat (hν : 0 < ν) (j : ℕ) :
    Real.Gamma (ν + j) = Real.Gamma ν * (ascPochhammer ℝ j).eval ν := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp := add_pos_of_pos_of_nonneg hν (Nat.cast_nonneg j)
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hp.ne', ih, ascPochhammer_succ_eval]
    ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
