module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Slot
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Evaluate the polarized response on its diagonal by the iterated
forward difference of a monomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open scoped Classical

variable {X I : Type} [Fintype X]

theorem difference_cards (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    ∑ S ∈ (range n).powerset, (-1:ℝ)^S.card * f (x+S.card) =
      (-1:ℝ)^n * (fwdDiff 1)^[n] f x := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [range_add_one,sum_powerset_insert (notMem_range_self),← sum_add_distrib,
      Function.iterate_succ_apply,pow_succ,mul_neg_one,neg_mul,← ih,← sum_neg_distrib]
    refine sum_congr rfl fun S hS => ?_
    have hs : n ∉ S := fun h => notMem_range_self (mem_powerset.mp hS h)
    rw [card_insert_of_notMem hs,Nat.cast_add,Nat.cast_one,← add_assoc,pow_succ,fwdDiff]
    ring

theorem difference_power (n : ℕ) :
    (∑ S ∈ (range n).powerset, (-1:ℝ)^S.card *
      (((S.card:ℝ)+1)^(n+1)-(S.card:ℝ)^(n+1))) = (-1:ℝ)^n * (n+1).factorial := by
  have h := difference_cards n (fwdDiff 1 (fun x : ℝ => x^(n+1))) 0
  rw [← Function.iterate_succ_apply,fwdDiff_iter_eq_factorial] at h
  simpa only [zero_add,fwdDiff,Pi.natCast_apply] using h

theorem response_homogeneous (p : Law X) (u : X → I) (n : ℕ) (D G : X → ℝ) (c : ℝ) :
    Fibre.response p u n (c • D) G = c^n • Fibre.response p u n D G := by
  funext x
  let q := slice p u x
  let V := fun z : ↥(fibre u x) => D z.val
  let W := fun z : ↥(fibre u x) => G z.val
  have he : Meet.Coefficient.row q n (fun _ => c • V) =
      c^n • Meet.Coefficient.row q n (fun _ => V) := by
    simpa using (Meet.Coefficient.row q n).map_smul_univ (fun _ => c) (fun _ => V)
  have hh := congrArg (fun L => L W) he
  simpa only [Meet.Coefficient.row_apply,_root_.smul_apply] using! hh

theorem singleSlot_diagonal (p : Law X) (u : X → I) (n : ℕ) (D G : X → ℝ) :
    singleSlot p u n D D G = Fibre.response p u (n+1) D G := by
  let F := Fibre.response p u (n+1) D G
  have he (S : Finset ℕ) :
      ((-1:ℤ)^S.card) •
        (Fibre.response p u (n+1) ((S.card:ℝ) • D + D) G -
          Fibre.response p u (n+1) ((S.card:ℝ) • D) G) =
        ((-1:ℝ)^S.card * (((S.card:ℝ)+1)^(n+1)-(S.card:ℝ)^(n+1))) • F := by
    rw [show (S.card:ℝ) • D + D = ((S.card:ℝ)+1) • D by rw [add_smul,one_smul],
      response_homogeneous,response_homogeneous,← sub_smul,mul_smul]
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,F]
  simp only [singleSlot,he,← sum_smul,difference_power,smul_smul]
  have ha : ((-1:ℝ)^n / ((n+1).factorial:ℝ)) * ((-1:ℝ)^n * (n+1).factorial) = 1 := by
    rw [div_mul_eq_mul_div,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,
      one_mul,div_self (by positivity)]
  rw [ha,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
