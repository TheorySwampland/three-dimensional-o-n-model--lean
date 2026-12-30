module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum

/-! A uniform bound and a two-point estimate with the same constant.
The cost of taking a difference of an arbitrary finite product is
absorbed by doubling the constant at each site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Finset

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]

structure Paired (t C : ℝ) (x y : X) : Prop where
  left : ‖x‖ ≤ C
  right : ‖y‖ ≤ C
  diff : ‖x-y‖ ≤ t * C

namespace Paired

variable {t C D : ℝ} {x y x' y' : X}

theorem nonneg (h : Paired t C x y) : 0 ≤ C := (norm_nonneg _).trans h.left

theorem mono (h : Paired t C x y) (ht : 0 ≤ t) (hCD : C ≤ D) : Paired t D x y :=
  ⟨h.left.trans hCD,h.right.trans hCD,h.diff.trans (mul_le_mul_of_nonneg_left hCD ht)⟩

theorem zero (ht : 0 ≤ t) (hC : 0 ≤ C) : Paired t C (0 : X) 0 :=
  ⟨by rwa [norm_zero],by rwa [norm_zero],by rw [sub_zero,norm_zero]; exact mul_nonneg ht hC⟩

theorem add (h : Paired t C x y) (h' : Paired t D x' y') : Paired t (C+D) (x+x') (y+y') := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.left h'.left),
    (norm_add_le _ _).trans (add_le_add h.right h'.right),?_⟩
  rw [add_sub_add_comm,mul_add]
  exact (norm_add_le _ _).trans (add_le_add h.diff h'.diff)

theorem sub (h : Paired t C x y) (h' : Paired t D x' y') : Paired t (C+D) (x-x') (y-y') := by
  refine ⟨(norm_sub_le _ _).trans (add_le_add h.left h'.left),
    (norm_sub_le _ _).trans (add_le_add h.right h'.right),?_⟩
  rw [sub_sub_sub_comm,mul_add]
  exact (norm_sub_le _ _).trans (add_le_add h.diff h'.diff)

theorem sum {ι : Type} {s : Finset ι} {f g : ι → X} {a : ι → ℝ}
    (hp : ∀ i ∈ s, Paired t (a i) (f i) (g i)) :
    Paired t (∑ i ∈ s, a i) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  refine ⟨(norm_sum_le _ _).trans (sum_le_sum fun i hi => (hp i hi).left),
    (norm_sum_le _ _).trans (sum_le_sum fun i hi => (hp i hi).right),?_⟩
  rw [← sum_sub_distrib,mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => (hp i hi).diff)

variable [NormedSpace ℝ X] [NormedSpace ℝ Y]

theorem smul (h : Paired t C x y) (a : ℝ) : Paired t (‖a‖ * C) (a • x) (a • y) := by
  constructor
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_left h.left (norm_nonneg _)
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_left h.right (norm_nonneg _)
  rw [← smul_sub,norm_smul,mul_left_comm t]
  exact mul_le_mul_of_nonneg_left h.diff (norm_nonneg _)

theorem linear (h : Paired t C x y) (L : X →L[ℝ] Y) : Paired t (‖L‖ * C) (L x) (L y) := by
  refine ⟨L.le_opNorm_of_le h.left,L.le_opNorm_of_le h.right,?_⟩
  rw [← map_sub,mul_left_comm]
  exact L.le_opNorm_of_le h.diff

variable {n : ℕ} {f g : Fin n → X} {a : Fin n → ℝ}

omit [NormedSpace ℝ X] in
private theorem variation (hp : ∀ i, Paired t (a i) (f i) (g i)) (i : Fin n) :
    (∏ j, if j = i then ‖f i - g i‖ else max ‖f j‖ ‖g j‖) ≤ t * ∏ j, a j := by
  have he : (∏ j, if j = i then t else 1) = t :=
    prod_ite_eq_of_mem' univ i (fun _ => t) (mem_univ i)
  rw [← he,← prod_mul_distrib]
  apply prod_le_prod₀
  · intro j _
    split
    · exact norm_nonneg _
    · exact le_max_of_le_left (norm_nonneg _)
  intro j _
  split
  · subst j; exact (hp i).diff
  · rw [one_mul]; exact max_le (hp j).left (hp j).right

theorem multiple (ht : 0 ≤ t) (L : X [×n]→L[ℝ] Y)
    (hp : ∀ i, Paired t (a i) (f i) (g i)) :
    Paired t (‖L‖ * ∏ i, 2 * a i) (L f) (L g) := by
  have hd (i) : a i ≤ 2 * a i := le_mul_of_one_le_left (hp i).nonneg (by norm_num)
  constructor
  · exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ => norm_nonneg _)
        fun i _ => (hp i).left.trans (hd _)) (norm_nonneg _))
  · exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ => norm_nonneg _)
        fun i _ => (hp i).right.trans (hd _)) (norm_nonneg _))
  refine (L.norm_image_sub_le' f g).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ => variation hp i).trans ?_)
    (norm_nonneg _)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin,mul_left_comm t]
  have hn : (n:ℝ) ≤ 2^n := by exact_mod_cast (show n ≤ 2^n from Nat.lt_two_pow_self.le)
  exact mul_le_mul_of_nonneg_right hn
    (mul_nonneg ht (prod_nonneg fun i _ => (hp i).nonneg))

end Paired
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
