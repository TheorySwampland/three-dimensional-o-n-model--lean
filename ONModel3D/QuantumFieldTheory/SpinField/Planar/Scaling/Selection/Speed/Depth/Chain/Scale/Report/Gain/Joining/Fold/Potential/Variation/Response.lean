module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Series
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Differentiate each finite conditional response with respect to the actual energy insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation

open Finset PowerSeries UniqueCFT.Report
open Meet.Taylor (response partition series multiply series_coeff raw_zero partition_unit)
open scoped Classical

variable {Ω : Type} [Fintype Ω] (p : Law Ω) (D W G : Ω → ℝ)

def connected : PowerSeries ℝ := response p D (G*W) - response p D G * response p D W

theorem connected_swap : connected p D W G = connected p D G W := by
  rw [connected,connected,mul_comm G W,mul_comm (response p D G)]

theorem raw (n : ℕ) :
    HasDerivAt (fun t : ℝ => coeff n (series p (D + t • W) G))
      (coeff n (X * series p D (G*W))) 0 := by
  cases n with
  | zero =>
    simp only [raw_zero,coeff_zero_X_mul]
    exact hasDerivAt_const _ _
  | succ n =>
    simp only [coeff_succ_X_mul,series_coeff,Law.mean,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,
      smul_eq_mul]
    apply HasDerivAt.fun_sum
    intro x _
    apply HasDerivAt.const_mul
    have h := (((hasDerivAt_id' (0:ℝ)).mul_const (W x)).const_add (D x)).pow (n+1)
    convert ((h.div_const ((n+1).factorial:ℝ)).const_mul (G x)) using 1
    simp only [Nat.add_sub_cancel,one_mul,zero_mul,add_zero,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp

theorem multiply_connected :
    X * connected p D W G * partition p D + response p D G * (X * series p D W) =
      X * series p D (G*W) := by
  rw [connected,← multiply p D (G*W),← multiply p D W]
  ring

theorem recurrence (n : ℕ) :
    coeff n (X * connected p D W G) = coeff n (X * series p D (G*W)) -
      ∑ i ∈ range n, (coeff i (X * connected p D W G) * coeff (n-i) (partition p D) +
        coeff i (response p D G) * coeff (n-i) (X * series p D W)) := by
  have he := congrArg (coeff n) (multiply_connected p D W G)
  rw [map_add,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,sum_range_succ,
    Nat.sub_self,partition_unit,coeff_zero_X_mul,mul_one,mul_zero] at he
  rw [← he,sum_add_distrib]
  ring

theorem variation (n : ℕ) :
    HasDerivAt (fun t : ℝ => coeff n (response p (D + t • W) G))
      (coeff n (X * connected p D W G)) 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [recurrence]
    simp_rw [Meet.Taylor.recursion p (D + _ • W) G n]
    refine (raw p D W G n).fun_sub (HasDerivAt.fun_sum ?_)
    intro i hi
    have hp := raw p D W 1 (n-i)
    rw [one_mul] at hp
    simpa only [zero_smul,add_zero,partition] using
      (ih i (mem_range.mp hi)).fun_mul hp

theorem successor (n : ℕ) :
    HasDerivAt (fun t : ℝ => coeff (n+1) (response p (D + t • W) G))
      (coeff n (connected p D W G)) 0 := by
  simpa only [coeff_succ_X_mul] using variation p D W G (n+1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation
end
