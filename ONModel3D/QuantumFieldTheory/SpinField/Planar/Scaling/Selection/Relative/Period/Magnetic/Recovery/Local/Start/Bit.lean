module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Response
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A constant vacuum plus the two tagged magnetic legs. Each
mark extracts exactly its own color with the chosen amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Start

open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Finset
open scoped Classical

variable {A E : Type} [Fintype A] [Nonempty A] [AddCommGroup E] [Module ℝ E]

local notation "Λ" => (A × Tag.Bits)


def count (A : Type) [Fintype A] := (Fintype.card (A × Tag.Bits) : ℝ)

theorem positive (A : Type) [Fintype A] [Nonempty A] : 0 < count A := by
  unfold count
  exact_mod_cast (Fintype.card_pos (α := A × Tag.Bits))

omit [Nonempty A] in
theorem mark (i : Fin 2) : ∑ w : Λ, Tag.mark i w = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm,Fintype.sum_prod_type]
  fin_cases i <;> norm_num [Fintype.sum_bool,Tag.mark,Tag.sign]

omit [Nonempty A] in
theorem crossed {i j : Fin 2} (h : i ≠ j) :
    ∑ w : Λ, Tag.mark i w * Tag.mark j w = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm,Fintype.sum_prod_type]
  fin_cases i <;> fin_cases j <;> first
    | exact (h rfl).elim
    | norm_num [Fintype.sum_bool,Tag.mark,Tag.sign]

omit [Nonempty A] in
theorem orthogonal (i j : Fin 2) :
    ∑ w : Λ, Tag.mark i w * Tag.mark j w = if i = j then count A else 0 := by
  by_cases h : i = j
  · rw [ite_eq_left h,h]
    have he (w : Λ) : Tag.mark j w * Tag.mark j w = 1 := by
      rw [← sq,← sq_abs,Tag.abs_mark,one_pow]
    simp only [he,sum_const,card_univ,nsmul_eq_mul,mul_one,count]
  rw [ite_eq_right h,crossed h]

def seed (a : ℝ) (b : E) (x : Fin 2 → E) (w : Λ) : E :=
  (count A)⁻¹ • (b + a • ∑ i, Tag.mark i w • x i)

theorem total (a : ℝ) (b : E) (x : Fin 2 → E) : ∑ w : Λ, seed a b x w = b := by
  rw [show (∑ w : Λ, seed a b x w) =
      (count A)⁻¹ • ∑ w : Λ, (b + a • ∑ i, Tag.mark i w • x i) from
      (Finset.smul_sum ..).symm,sum_add_distrib,← Finset.smul_sum,sum_comm (s := univ) (t := univ)]
  simp only [← Finset.sum_smul,mark,zero_smul,sum_const_zero,smul_zero,add_zero,
    sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ (positive A).ne' _

theorem color (a : ℝ) (b : E) (x : Fin 2 → E) (i : Fin 2) :
    ∑ w : Λ, Tag.mark i w • seed a b x w = a • x i := by
  simp only [seed,smul_comm (Tag.mark i _) (count A)⁻¹,smul_add,smul_comm (Tag.mark i _) a,
    ← Finset.smul_sum,sum_add_distrib,← Finset.sum_smul,mark,zero_smul,smul_zero,zero_add]
  simp only [Finset.smul_sum (r := Tag.mark i _),smul_smul (Tag.mark i _)]
  rw [sum_comm]
  simp only [← Finset.sum_smul,orthogonal,ite_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]
  rw [smul_comm a,inv_smul_smul₀ (positive A).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Start
end
