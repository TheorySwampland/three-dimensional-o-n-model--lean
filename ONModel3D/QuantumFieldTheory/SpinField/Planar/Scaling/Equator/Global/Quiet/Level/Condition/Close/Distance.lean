module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Register
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional Hellinger cost of erasing one part of a record.
Only the averaged cost is asserted, so null records are harmless. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close

open MeasureTheory UniqueCFT.Entropy
open Equator.Prior.Square (shannon weight_swap shannon_split)

theorem root_cost {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b = 0 → a = 0) :
    (√a-√b)^2 ≤ a * (Real.log a - Real.log b) + (b-a) := by
  by_cases h₁ : a = 0
  · simp [h₁,Real.sq_sqrt hb]
  have h₂ : 0 < b := hb.lt_of_ne (Ne.symm (mt h h₁))
  have h₃ := ha.lt_of_ne (Ne.symm h₁)
  have ha' := Real.sqrt_pos.mpr h₃
  have hb' := Real.sqrt_pos.mpr h₂
  have h₄ := Real.log_le_sub_one_of_pos (div_pos hb' ha')
  rw [Real.log_div hb'.ne' ha'.ne',Real.log_sqrt hb,Real.log_sqrt ha] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₄ ha
  have h₆ : a * (√b / √a) = √a * √b := by
    rw [← mul_div_assoc,div_eq_iff ha'.ne',mul_right_comm,Real.mul_self_sqrt ha]
  rw [mul_sub a (_ / _) 1,h₆] at h₅
  linarith only [h₅,Real.sq_sqrt ha,Real.sq_sqrt hb]

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool)) {Z A B U : Finset ι}

def cost (A B : Finset ι) :=
  ∑ x : Pattern A, weight ν x * ∑ y : Pattern B,
    (√(weight (PinnedLaw ν x) y) - √(weight ν y))^2

private theorem point (hd : Disjoint A B) (x : Pattern A) (y : Pattern B) :
    weight ν x * (√(weight (PinnedLaw ν x) y) - √(weight ν y))^2 ≤
    weight ν x * (weight (PinnedLaw ν x) y * Real.log (weight (PinnedLaw ν x) y)) -
      weight ν y * Real.log (weight ν y) * weight (PinnedLaw ν y) x +
      weight ν x * (weight ν y - weight (PinnedLaw ν x) y) := by
  have h := weight_swap ν hd x y
  rw [mul_right_comm (weight ν y),← h]
  by_cases hx : weight ν x = 0
  · simp [hx]
  have hc := root_cost (weight_nonneg (PinnedLaw ν x) y) (weight_nonneg ν y) (fun hy => by
    rw [hy,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hx)
  linarith only [mul_le_mul_of_nonneg_left hc (weight_nonneg ν x)]

theorem cost_le (hd : Disjoint A B) :
    cost ν A B ≤ shannon ν B -
      ∑ x : Pattern A, weight ν x * shannon (PinnedLaw ν x) B := by
  have h (x : Pattern A) := Finset.sum_le_sum
    (s := Finset.univ) (fun y _ => point ν hd x y)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    sum_weight,sub_self,mul_zero,add_zero] at h
  refine (Finset.sum_le_sum (s := Finset.univ) fun x _ => h x).trans_eq ?_
  rw [Finset.sum_sub_distrib,Finset.sum_comm (f := fun x y =>
    weight ν y * Real.log (weight ν y) * weight (PinnedLaw ν y) x)]
  simp only [shannon,← Finset.mul_sum,sum_weight,mul_one,mul_neg,Finset.sum_neg_distrib]
  ring

theorem conditional_cost (hz : Disjoint Z A) (hb : Disjoint (Z ∪ A) B) (hu : Z ∪ A ∪ B = U) :
    ∑ z : Pattern Z, weight ν z * cost (PinnedLaw ν z) A B ≤
      shannon ν (Z ∪ A) + shannon ν (Z ∪ B) - shannon ν U - shannon ν Z := by
  have h₁ : Disjoint Z B := hb.mono_left Finset.subset_union_left
  have h₂ : Disjoint A B := hb.mono_left Finset.subset_union_right
  have h₃ : shannon ν U = shannon ν (Z ∪ A) +
      ∑ z : Pattern Z, weight ν z * ∑ x : Pattern A, weight (PinnedLaw ν z) x *
        shannon (PinnedLaw (PinnedLaw ν z) x) B := by
    rw [shannon_split ν hb hu,← (split hz rfl).symm.sum_comp,Fintype.sum_prod_type]
    simp only [weight_split,← pinned_pinned,mul_assoc,Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    mul_le_mul_of_nonneg_left (cost_le (PinnedLaw ν z) h₂) (weight_nonneg ν z)).trans_eq ?_
  rw [h₃,shannon_split ν h₁ rfl]
  simp only [mul_sub,Finset.sum_sub_distrib]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close
end
