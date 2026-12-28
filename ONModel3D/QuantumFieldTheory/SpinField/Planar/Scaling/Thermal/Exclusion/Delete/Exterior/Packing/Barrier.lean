module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Factorial
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-! Scalar comparison for a hierarchy with derivative cost
proportional to the next order. A finite-depth error needs no uniform
bound in the external label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

open Filter
open scoped Topology

variable {a b q t : ℝ}

def coefficient (m n : ℕ) := ((m+1).ascFactorial n : ℝ) / n.factorial

theorem coefficient_step (m n : ℕ) :
    coefficient m (n+1) * (n+1) = (m+1) * coefficient (m+1) n := by
  unfold coefficient
  rw [Nat.factorial_succ,Nat.ascFactorial_succ,← Nat.succ_ascFactorial]
  push_cast
  field_simp

def barrier (a b q : ℝ) (m n : ℕ) (t : ℝ) :=
  a / (1-q*t)^(m+1) + b * coefficient m n * (q*t)^n

theorem barrier_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hu : q < 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (m n : ℕ) : 0 ≤ barrier a b q m n t := by
  have ht' := ht.1
  have he := sub_pos.mpr ((mul_le_of_le_one_right hq ht.2).trans_lt hu)
  unfold barrier coefficient
  positivity

theorem barrier_zero (a b q : ℝ) (m n : ℕ) : barrier a b q m (n+1) 0 = a := by
  simp [barrier]

theorem barrier_start (ha : 0 ≤ a) (b : ℝ) (hq : 0 ≤ q) (hu : q < 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    b ≤ barrier a b q m 0 t := by
  have he := sub_pos.mpr ((mul_le_of_le_one_right hq ht.2).trans_lt hu)
  simp only [barrier,coefficient,Nat.ascFactorial_zero,Nat.factorial_zero,Nat.cast_one,
    div_one,pow_zero,mul_one]
  exact le_add_of_nonneg_left (by positivity)

theorem barrier_deriv (a b : ℝ) (hq : 0 ≤ q) (hu : q < 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (m n : ℕ) :
    HasDerivAt (barrier a b q m (n+1)) ((m+1)*q*barrier a b q (m+1) n t) t := by
  have he := sub_pos.mpr ((mul_le_of_le_one_right hq ht.2).trans_lt hu)
  have hd : HasDerivAt (fun t => q*t) q t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul q
  have h₁ : HasDerivAt (fun u => a / (1-q*u)^(m+1))
      ((m+1)*q*(a/(1-q*t)^((m+1)+1))) t := by
    convert! (hasDerivAt_const t a).div ((hd.const_sub 1).pow (m+1))
      (show (1-q*t)^(m+1) ≠ 0 by positivity) using 1
    simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    field_simp
    ring
  have h₂ : HasDerivAt (fun u => b*coefficient m (n+1)*(q*u)^(n+1))
      ((m+1)*q*(b*coefficient (m+1) n*(q*t)^n)) t := by
    convert! (hd.pow (n+1)).const_mul (b*coefficient m (n+1)) using 1
    rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    linear_combination -b * q * (q*t)^n * coefficient_step m n
  convert! h₁.add h₂ using 1
  unfold barrier
  ring

theorem barrier_limit (a b : ℝ) (hq : 0 ≤ q) (hu : q < 1) :
    Tendsto (fun n => barrier a b q 0 n 1) atTop (𝓝 (a/(1-q))) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hu).const_mul b
  have hx (n : ℕ) : coefficient 0 n = 1 := by
    rw [coefficient,zero_add,Nat.one_ascFactorial,div_self (by positivity)]
  simp only [barrier,mul_one,zero_add,pow_one,hx]
  simpa only [mul_zero,add_zero] using h.const_add (a/(1-q))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing
