module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Direction
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Positivity

/-! A fixed interpolation constant for the plane spanned by a
displacement and a test direction. Only finitely many scalar rays
are used at any prescribed source cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane

open Finset Polynomial

def interpolationCost (m k : ℕ) : ℝ :=
  1 + ∑ i ∈ range (m+1), ∑ h ∈ range (k+1),
    |(Lagrange.basis (range (m+1)) (fun j => (j:ℝ)) i).coeff h|

theorem interpolationCost_one (m k : ℕ) : 1 ≤ interpolationCost m k :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

theorem interpolation {m : ℕ} {f : Polynomial ℝ} (hf : f.natDegree ≤ m) (k : ℕ) :
    ∑ h ∈ range (k+1), |f.coeff h| ≤
      interpolationCost m k * ∑ i ∈ range (m+1), |f.eval (i:ℝ)| := by
  let L := Lagrange.basis (range (m+1)) (fun j => (j:ℝ))
  have hd : f.degree < ((range (m+1)).card : WithBot ℕ) := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hf))
  have he := Lagrange.eq_interpolate
    (show Set.InjOn (fun j : ℕ => (j:ℝ)) (range (m+1)) from Nat.cast_injective.injOn) hd
  rw [Lagrange.interpolate_apply] at he
  have hc (h : ℕ) :
      |f.coeff h| ≤ ∑ i ∈ range (m+1), |f.eval (i:ℝ)| * |(L i).coeff h| := by
    conv_lhs => rw [he, finsetSum_coeff]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [coeff_C_mul, abs_mul]
  refine (sum_le_sum (fun h _ => hc h)).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact (single_le_sum (f := fun i => ∑ h ∈ range (k+1), |(L i).coeff h|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hi).trans (le_add_of_nonneg_left zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane
