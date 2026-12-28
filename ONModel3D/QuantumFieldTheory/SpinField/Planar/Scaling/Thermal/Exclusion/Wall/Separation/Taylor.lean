module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Cylinder
public import UniqueCFT.Field.MomentDeterminationBound
import Mathlib.Analysis.Calculus.Taylor
import OSReconstruction.SCV.FourierLaplaceCore

/-! A finite Taylor estimate for an arbitrary real reading. An even
order controls the remainder by a moment at a doubled argument.
Only the limiting law will need an exponential moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Taylor

open Filter MeasureTheory
open scoped Topology

def degree (n : ℕ) := 2*n+1
def size (n : ℕ) := degree n + 1

def expansion (x : ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range (size n), (x : ℂ)^k * Complex.I^k / k.factorial

def error (x : ℝ) (n : ℕ) := (2*x) ^ size n / (size n).factorial

private theorem estimate (x : ℝ) (n : ℕ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - expansion x n‖ ≤
      |x| ^ size n / (degree n).factorial := by
  let c := (x : ℂ) * Complex.I
  let f := fun t : ℝ => Complex.exp (c * t)
  have hf : ∀ l, ContDiff ℝ l f := fun l =>
    (contDiff_const.mul Complex.ofRealCLM.contDiff : ContDiff ℝ l (fun t : ℝ => c * t)).cexp
  have hd (k : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      iteratedDerivWithin k f (Set.Icc 0 1) t = c^k * f t := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hf _).contDiffAt ht]
    exact congrFun (SCV.iteratedDeriv_cexp_const_mul_real k c) t
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin (degree n + 1) f (Set.Icc 0 1) t‖ ≤ |x| ^ size n := by
    have he : f t = Complex.exp (((x*t : ℝ) : ℂ) * Complex.I) := by
      unfold f c
      rw [Complex.ofReal_mul,mul_right_comm]
    rw [hd _ _ ht, norm_mul, he, Complex.norm_exp_ofReal_mul_I, mul_one,
      norm_pow,show ‖c‖ = |x| by simp [c]]
    exact le_rfl
  have h := taylor_mean_remainder_bound (n := degree n) (hf _).contDiffOn
    (Set.right_mem_Icc.mpr zero_le_one) hbound
  have he : taylorWithinEval f (degree n) (Set.Icc 0 1) 0 1 = expansion x n := by
    rw [taylor_within_apply,expansion,size]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hd _ _ (Set.left_mem_Icc.mpr zero_le_one)]
    simp [f,c,Complex.real_smul,mul_pow,div_eq_inv_mul]
  rw [he, sub_zero, one_pow, mul_one, show f 1 = Complex.exp (x * Complex.I) by simp [f,c]] at h
  exact h

/-- The single omitted even moment controls the error for every real x. -/
theorem bound (x : ℝ) (n : ℕ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - expansion x n‖ ≤ error x n := by
  have hs : Even (size n) := ⟨n+1, by unfold size degree; omega⟩
  have h₂ : (size n : ℝ) ≤ (2 : ℝ) ^ size n := by
    exact_mod_cast (size n).lt_two_pow_self.le
  apply (estimate x n).trans
  rw [error,mul_pow, ← hs.pow_abs x,size,Nat.factorial_succ,Nat.cast_mul,
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← mul_assoc,mul_comm (|x| ^ _) _]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Taylor
