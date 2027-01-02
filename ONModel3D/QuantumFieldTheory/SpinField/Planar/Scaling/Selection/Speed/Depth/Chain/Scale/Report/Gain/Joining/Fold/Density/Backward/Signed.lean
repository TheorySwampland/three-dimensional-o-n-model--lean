module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Weighted
import Mathlib.Tactic.Ring

/-! Realize the column as a signed test functional. Its coefficients use the true zero-based row index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward

open Finset Reference PowerSeries WordJet
open Actual Actual.Ancestor

open Recovery.Letter (Word)
open WordJet
open scoped Classical

variable {A : Type} [Fintype A] {s : ℕ}
    (L : Reverse.Row A s) (F T : ℕ → Reverse.Row A s)

def value (T : ℕ → Reverse.Row A s) (z : Word A s) : Direction :=
  PowerSeries.mk fun k => T k (Pi.single z 1)

def signed (T : ℕ → Reverse.Row A s) (g : Word A s → Direction) : Direction :=
  ∑ z, value T z * g z

theorem signed_coeff (f : Reverse.Test A s) (d : ℕ) :
    coeff d (signed T (fun z => C (f z))) = T d f := by
  rw [signed,map_sum]
  simp only [coeff_mul_C,value,coeff_mk]
  exact Advance.rowExpansion _ _

theorem signed_terms (g : Word A s → Direction) (n : ℕ) :
    coeff n (signed T g) = ∑ j ∈ range (n+1), T (n-j) (fun z => coeff j (g z)) := by
  rw [signed,map_sum]
  simp_rw [mul_comm (value T _),coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simpa only [value,coeff_mk,mul_comm] using
    Advance.rowExpansion (T (n-j)) (fun z => coeff j (g z))

omit [Fintype A] in
theorem value_rate (z : Word A s) :
    Rate (fun t : ℝ => Advance.value L (fun d => F d + t • T d) z) (X * value T z) := by
  intro n
  cases n with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff_apply,Advance.value_base,map_mul,constantCoeff_X,zero_mul]
    exact hasDerivAt_const (0:ℝ) _
  | succ n =>
    simp only [Advance.value_succ,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      coeff_succ_X_mul,value,coeff_mk]
    simpa only [one_mul] using!
      ((hasDerivAt_id' (0:ℝ)).mul_const (T n (Pi.single z 1))).const_add (F n (Pi.single z 1))

theorem weighted_rate {g : ℝ → Word A s → Direction} {h : Word A s → Direction}
    (hg : ∀ z, Rate (fun t => g t z) (X*h z)) :
    Rate (fun t : ℝ => Advance.weighted L (fun d => F d + t • T d) (g t))
      (X * (signed T (g 0) + Advance.weighted L F h)) := by
  simp only [Advance.weighted,signed,← sum_add_distrib,mul_sum]
  refine Rate.sum (F := fun z t => Advance.value L (fun d => F d + t • T d) z * g t z)
    fun z _ => ?_
  have hv := (value_rate L F T z).mul (hg z)
  simp only [zero_smul,add_zero] at hv
  rw [mul_add,← mul_assoc X (value T z),mul_left_comm X (Advance.value _ _ _)]
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward
end
