module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Route
import Mathlib.Tactic.FinCases

/-! Averaging over the colour of an erased interaction slot. The
factor is exactly a half on both sides of the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

open Finset

variable {I V : Type} [DecidableEq I]

private def flip (j : I) : (I → Fin 2) ≃ (I → Fin 2) :=
  Equiv.mk (fun f => Function.update f j (dual true (f j)))
    (fun f => Function.update f j (dual true (f j)))
    (by intro f; simp) (by intro f; simp)

variable [Fintype I]

theorem half_sum (j : I) (k : Fin 2) (F : (I → Fin 2) → ℝ)
    (h : ∀ f g : I → Fin 2, (∀ i, i ≠ j → f i = g i) → F f = F g) :
    (∑ f : I → Fin 2, if f j = k then F f else 0) = (∑ f, F f) / 2 := by
  let G (f : I → Fin 2) := if f j = k then F f else 0
  have he (f : I → Fin 2) : G f + G (flip j f) = F f := by
    have hg : F (flip j f) = F f := h _ _ fun i hi => Function.update_of_ne hi _ _
    have ht : flip j f j = dual true (f j) := Function.update_self ..
    unfold G
    rw [hg, ht]
    generalize f j = l
    fin_cases l <;> fin_cases k <;> norm_num [dual]
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_two]
  change (∑ f, G f) + (∑ f, G f) = _
  conv_lhs => rhs; rw [← (flip j).sum_comp G]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun f _ => he f

variable [Fintype V]

def total (m : Bool) (r : I → Option (Fin 2)) (p q : I → V) (s : Finset I) : ℝ :=
  ∑ f, term m r p q s f

theorem sum_term (j : I) (P : Prop) [Decidable P] (k : Fin 2) (m : Bool)
    (r : I → Option (Fin 2)) (p q : I → V) (s : Finset I) :
    (∑ f : I → Fin 2, if P ∧ f j = k then term m r p q (s.erase j) f else 0) =
      if P then total m r p q (s.erase j) / 2 else 0 := by
  by_cases h : P
  · simp only [h, true_and, ite_true, total]
    exact half_sum _ _ _ fun f g hg => term_congr _ _ _ _ fun _ hi => hg _ (mem_erase.mp hi).1
  simp [h]

private theorem sum_all (p q : I → V) (s : Finset I) (m : Bool) :
    (∑ f, read m p q f s) =
      mean (∏ i : I, ∑ c, if i ∈ s then pair m c (p i) (q i) else 1) := by
  rw [Fintype.prod_sum, map_sum]
  refine sum_congr rfl fun f _ => ?_
  simp only [read, diagram, ← prod_filter, filter_mem_eq_inter, univ_inter]

theorem free (r : I → Option (Fin 2)) (p q : I → V) (s : Finset I)
    (h : ∀ i ∈ s, r i = none) :
    total false r p q s ≤ total true r p q s := by
  have he (m : Bool) (f : I → Fin 2) : read m p q (paint m r f) s = read m p q f s := by
    unfold read diagram
    exact congrArg mean (prod_congr rfl fun i hi => by simp [paint, h i hi])
  classical
  have h₁ : total false r p q s ≤ ∑ f, read false p q f s := by
    refine sum_le_sum fun f _ => ?_
    simp only [term, he]
    split
    · exact le_rfl
    · exact read_nonneg ..
  refine h₁.trans_eq ?_
  simp only [total, term_true, he]
  rw [sum_all, sum_all]
  refine congrArg mean (prod_congr rfl fun i _ => ?_)
  by_cases hi : i ∈ s
  · simpa only [hi, ite_true] using pair_sum_eq (p i) (q i)
  simp [hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
