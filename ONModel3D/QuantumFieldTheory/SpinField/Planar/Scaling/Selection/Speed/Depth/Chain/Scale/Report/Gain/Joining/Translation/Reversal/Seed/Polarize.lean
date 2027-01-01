module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Prices
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum

/-! Products of legal real prices distinguish every mass of a finite word table. Use a difference of two allowed values at each selected site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset
open scoped Classical
open Recovery.Letter (Word)

variable {A : Type} [Fintype A] {Z : Finset Site} {m : ℕ}

private def indicatorPrice (x : ↥Z → Word A m) (S : Finset ↥Z) :
    Experiment.PricesAt A m Z where
  factor i w := if i ∈ S then (if w = x i then 3/2 else 1/2) else 1
  bounds i w := by split_ifs <;> norm_num

omit [Fintype A] in
private theorem indicator_sum (x w : ↥Z → Word A m) :
    (if w = x then (1:ℝ) else 0) =
      ∑ S ∈ (univ : Finset ↥Z).powerset, (∏ i, (indicatorPrice x S).factor i (w i)) *
        (∏ _i ∈ univ \ S, (-(1/2):ℝ)) := by
  let p := fun i => if w i = x i then (3/2:ℝ) else 1/2
  have h (i) : p i + -(1/2) = (if w i = x i then 1 else 0) := by unfold p; split <;> norm_num
  have he : (∏ i, (p i + -(1/2))) = if w = x then 1 else 0 := by
    simp only [h]
    by_cases hw : w = x
    · simp [hw]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
    rw [ite_eq_right hw]
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  rw [← he,prod_add p (fun _ => (-(1/2):ℝ)) univ]
  refine sum_congr rfl fun S _ => congrArg (· * _) ?_
  have hp := (prod_ite_mem univ S p).symm
  rw [univ_inter] at hp
  refine hp.trans (prod_congr rfl fun i _ => ?_)
  by_cases hi : i ∈ S
  · by_cases h : w i = x i <;> simp only [indicatorPrice,p,hi,h,ite_true,ite_false]
  simp only [indicatorPrice,hi,ite_false]

theorem price_ext {p q : (↥Z → Word A m) → ℝ}
    (h : ∀ c : Experiment.PricesAt A m Z,
      (∑ w, p w * ∏ i, c.factor i (w i)) = ∑ w, q w * ∏ i, c.factor i (w i)) :
    p = q := by
  funext x
  have h' (r : (↥Z → Word A m) → ℝ) :
      r x = ∑ S ∈ (univ : Finset ↥Z).powerset, (∑ w, r w *
        ∏ i, (indicatorPrice x S).factor i (w i)) * (∏ _i ∈ univ \ S, (-(1/2):ℝ)) := by
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum,← indicator_sum,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [h' p,h' q]
  exact sum_congr rfl fun S _ => congrArg (· * _) (h (indicatorPrice x S))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
