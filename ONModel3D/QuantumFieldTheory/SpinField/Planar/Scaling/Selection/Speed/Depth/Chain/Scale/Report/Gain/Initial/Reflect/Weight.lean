module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the difference of two means of a common nonnegative
reading. The small contrast part costs its size times the two means,
and only the reading on the exceptional part is charged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset Reference MeasureTheory
open Meet (contrast)
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] {R : ℕ}
    {p q : Letters A} {F : Word A R → ℝ} {U V : Set (Word A R)}

/-- The mean of an output test after its private randomness is averaged. -/
def gross (p : Letters A) (F : Word A R → ℝ) : ℝ :=
  ∑ x, entries p (box R) x * F x

/-- The part charged to an event of the two input laws. -/
def amount (p q : Letters A) (F : Word A R → ℝ) (U : Set (Word A R)) : ℝ :=
  ∑ x with x ∈ U, (entries p (box R) x + entries q (box R) x) * F x

theorem amount_nonneg (p q : Letters A) (h : ∀ x, 0 ≤ F x) (U : Set (Word A R)) :
    0 ≤ amount p q F U :=
  sum_nonneg fun x _ => mul_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) (h x)

theorem amount_both (p q : Letters A) (h : ∀ x, F x ≤ 1) (U : Set (Word A R)) :
    amount p q F U ≤ both p q (box R) U := by
  rw [both_eq]
  exact sum_le_sum fun x _ => mul_le_of_le_one_right
    (add_nonneg measureReal_nonneg measureReal_nonneg) (h x)

theorem amount_union (p q : Letters A) (h : ∀ x, 0 ≤ F x) (U V : Set (Word A R)) :
    amount p q F (U ∪ V) ≤ amount p q F U + amount p q F V := by
  simp only [amount, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hx : 0 ≤ (entries p (box R) x + entries q (box R) x)*F x :=
    mul_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) (h x)
  by_cases hu : x ∈ U <;> by_cases hv : x ∈ V <;>
    simp [hu, hv]
  linarith only [hx]

theorem amount_family {ι : Type*} (p q : Letters A) (h : ∀ x, 0 ≤ F x)
    (I : Finset ι) (U : ι → Set (Word A R)) :
    amount p q F (⋃ i ∈ I, U i) ≤ ∑ i ∈ I, amount p q F (U i) := by
  simp only [amount, sum_filter]
  rw [sum_comm (s := I)]
  refine sum_le_sum fun x _ => ?_
  let z := (entries p (box R) x + entries q (box R) x) * F x
  have hn (i : ι) (_ : i ∈ I) : 0 ≤ (if x ∈ U i then z else 0) := by
    split
    · exact mul_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) (h x)
    exact le_rfl
  split
  next hx =>
    obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp hx
    exact (ite_eq_left hu).symm.le.trans (single_le_sum hn hi)
  exact sum_nonneg hn

theorem amount_all (p q : Letters A) (F : Word A R → ℝ) :
    amount p q F Set.univ = gross p F + gross q F := by
  simp only [amount, Set.mem_univ, filter_true, add_mul, sum_add_distrib, gross]

theorem amount_indicator (p q : Letters A) (Γ U : Set (Word A R)) :
    amount p q (fun x => if x ∈ Γ then 1 else 0) U = both p q (box R) (Γ ∩ U) := by
  rw [both_eq]
  simp only [amount, sum_filter, mul_ite, mul_one, mul_zero]
  refine sum_congr rfl fun x _ => ?_
  by_cases hg : x ∈ Γ <;> by_cases hu : x ∈ U <;> simp [hg, hu]

theorem gross_le (h : ∀ x, 0 ≤ F x) {t : ℝ} (ht : 0 ≤ t)
    (he : ∀ x ∉ U, |contrast (entries p (box R) x) (entries q (box R) x)| ≤ t) :
    |gross p F - gross q F| ≤ t * (gross p F + gross q F) + amount p q F U := by
  rw [← amount_all]
  unfold gross amount
  simp only [Set.mem_univ, filter_true]
  rw [← sum_sub_distrib, mul_sum, sum_filter, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  let a := entries p (box R) x
  let b := entries q (box R) x
  have ha : 0 ≤ a := measureReal_nonneg
  have hb : 0 ≤ b := measureReal_nonneg
  rw [← sub_mul, abs_mul, abs_of_nonneg (h x)]
  by_cases hu : x ∈ U
  · rw [ite_eq_left hu]
    have h₀ : |a-b| ≤ a+b := abs_le.mpr ⟨by linarith only [ha,hb], by linarith only [ha,hb]⟩
    exact (mul_le_mul_of_nonneg_right h₀ (h x)).trans
      (le_add_of_nonneg_left (mul_nonneg ht (mul_nonneg (add_nonneg ha hb) (h x))))
  rw [ite_eq_right hu, add_zero, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (h x)
  rcases (add_nonneg ha hb).eq_or_lt with hz | hz
  · change |a-b| ≤ t*(a+b)
    rw [← hz, mul_zero]
    exact abs_nonpos_iff.mpr (by linarith only [ha,hb,hz])
  have hm : |contrast a b| ≤ t := he x hu
  rwa [contrast, abs_div, abs_of_pos hz, div_le_iff₀ hz] at hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
