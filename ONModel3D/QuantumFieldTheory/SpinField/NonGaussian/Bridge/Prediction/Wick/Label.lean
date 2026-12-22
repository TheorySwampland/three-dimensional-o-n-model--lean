module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.LinearCombination

/-! Square-free products in the finite adaptive Wick comparison.
A vector records the value of the functional on the product over
each set of remaining labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick

open scoped ComplexConjugate
variable {I : Type} [DecidableEq I]

abbrev Vec (I : Type) := Finset I → ℂ

def product (b : I → ℂ) : Vec I := fun S => ∏ i ∈ S, b i

def cut (i : I) (z : Vec I) : Vec I := fun S => if i ∈ S then z (S.erase i) else 0

def diff (d : I → ℂ) (z : Vec I) : Vec I := fun S => ∑ i ∈ S, d i * z (S.erase i)

variable {S : Finset I} {i j : I}

theorem cut_in (h : i ∈ S) (z : Vec I) : cut i z S = z (S.erase i) := ite_eq_left h

theorem cut_out (h : i ∉ S) (z : Vec I) : cut i z S = 0 := ite_eq_right h

theorem cut_comm (i j : I) (z : Vec I) : cut i (cut j z) = cut j (cut i z) := by
  funext S
  by_cases h : i = j
  · subst j; rfl
  simp only [cut,Finset.mem_erase,h,Ne.symm h,ne_eq,not_false_eq_true,true_and,
    Finset.erase_right_comm (a := i) (b := j)]
  split_ifs <;> rfl

theorem diff_eq [Fintype I] (d : I → ℂ) (z : Vec I) (S : Finset I) :
    diff d z S = ∑ i, d i * cut i z S := by
  simp only [cut,mul_ite,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,diff]

theorem cut_diff (i : I) (d : I → ℂ) (z : Vec I) : cut i (diff d z) = diff d (cut i z) := by
  funext S
  by_cases hi : i ∈ S
  · rw [cut_in hi,diff,diff,← Finset.sum_erase_add _ _ hi]
    simp only [cut,Finset.mem_erase,ne_eq,not_true_eq_false,false_and,ite_false,mul_zero,add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_left ⟨(Finset.mem_erase.mp hj).1.symm,hi⟩,Finset.erase_right_comm]
  rw [cut_out hi,diff]
  exact (Finset.sum_eq_zero fun j _ => by rw [cut_out
    (show i ∉ S.erase j from fun h => hi (Finset.mem_erase.mp h).2),mul_zero]).symm

theorem diff_comm (d e : I → ℂ) (z : Vec I) : diff d (diff e z) = diff e (diff d z) := by
  funext S
  simp only [diff,Finset.mul_sum]
  have he (a b : I → ℂ) :
      (∑ i ∈ S, ∑ j ∈ S.erase i, a i * (b j * z ((S.erase i).erase j))) =
      ∑ i ∈ S, ∑ j ∈ S, if j = i then 0 else a i * (b j * z ((S.erase i).erase j)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_erase_add _ _ hi,ite_eq_left rfl,add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact (ite_eq_right (Finset.mem_erase.mp hj).1).symm
  rw [he,he,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  rw [ite_eq_right h,ite_eq_right (Ne.symm h),Finset.erase_right_comm,mul_left_comm]

theorem diff_add (d : I → ℂ) (z u : Vec I) :
    diff d (z+u) = diff d z + diff d u := by
  ext S : 1
  simp only [diff,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem diff_smul (d : I → ℂ) (z : Vec I) (t : ℂ) :
    diff d (t • z) = t • diff d z := by
  funext S
  simp only [diff,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick
end
