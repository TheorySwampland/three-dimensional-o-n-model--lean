module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision.Moment
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Pair a real-rooted approximant with its reflection at zero. The resulting squared reciprocal roots give nonnegative sampling weights even before the coefficient limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision

open Polynomial Filter
open scoped Topology
variable {I : Type} [DecidableEq I] {w : I → ℝ} {S : Finset I} {i : I} {k n : ℕ}

def paired (c : ℕ → ℝ) (n : ℕ) :=
  (n.factorial:ℝ) * (-2:ℝ)^n *
    ∑ j ∈ Finset.range (2*n+1), c j * (-1)^j * c (2*n-j)

theorem paired_cont (n : ℕ) : Continuous (fun c => paired c n) := by
  unfold paired
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    ((continuous_apply _).mul continuous_const).mul (continuous_apply _))

omit [DecidableEq I] in
theorem expanded (r : I → ℝ) (S : Finset I) :
    let p := ∏ i ∈ S, (1-C (r i)*X)
    p.comp (C (-1)*X)*p =
      expand ℝ 2 ((series (fun i => 2*r i^2) S).comp (C (-1/2)*X)) := by
  intro p
  unfold p series
  rw [prod_comp,prod_comp,← Finset.prod_mul_distrib,map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sub_comp,one_comp,mul_comp,C_comp,X_comp,add_comp,map_add,map_one,
    map_mul,expand_C,expand_X]
  rw [← map_mul C (2:ℝ) (r i ^ 2),← mul_assoc (C (2*r i^2)),← map_mul,show 2*r i^2*(-1/2) = -(r i)^2 by ring]
  simp only [map_neg,map_one,map_pow]
  ring

theorem represents {p : ℝ[X]} (hs : p.Splits) (h₀ : p.eval 0 = 1) :
    ∃ (k : ℕ) (w : Fin k → ℝ), 0 ≤ w ∧ paired p.coeff = draw w Finset.univ := by
  obtain ⟨k,r,hr⟩ := LeeYang.factorization hs h₀
  let w (i : Fin k) := 2 * r i^2
  refine ⟨k,w,fun i => mul_nonneg zero_le_two (sq_nonneg _),?_⟩
  have he : p.comp (C (-1)*X)*p =
      expand ℝ 2 ((series w Finset.univ).comp (C (-1/2)*X)) := by
    rw [hr]
    exact expanded r _
  funext n
  have h := congrArg (fun f : ℝ[X] => f.coeff (2*n)) he
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_expand_mul' (by decide)] at h
  simp only [comp_C_mul_X_coeff] at h
  rw [paired,h,draw,mul_assoc,mul_left_comm ((-2:ℝ)^n),← mul_pow]
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision
end
