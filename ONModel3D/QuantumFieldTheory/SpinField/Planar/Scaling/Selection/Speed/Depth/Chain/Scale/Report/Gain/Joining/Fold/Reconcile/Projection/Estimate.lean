module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-! A single cost for projecting all rows of a finite table. The
bound only involves the two fixed real coordinate arrays. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Finset

variable {κ ι : Type} [Fintype κ] [Fintype ι] (P : ι × κ → ℝ) (S : κ × ι → ℝ)

def row (M : κ → κ → ℝ) (a : ι) (c : κ) := ∑ d, P (a,d) * M d c

def restore (v : κ → ℝ) (c : κ) := ∑ b, (∑ d, v d * S (d,b)) * P (b,c)

def cost := 1 + ∑ c : κ, ∑ b : ι, (∑ d : κ, |S (d,b)|) * |P (b,c)|

theorem cost_pos : 0 < cost P S := by unfold cost; positivity

def Prepared (M : κ → κ → ℝ) (E : ℝ) : Prop :=
  ∀ a, ∃ v, restore P S v = v ∧ ∀ c, |row P M a c - v c| ≤ E / cost P S

theorem change (x y : κ → ℝ) {δ : ℝ} (h : ∀ c, |x c - y c| ≤ δ) (c : κ) :
    |restore P S x c - restore P S y c| ≤ δ * (cost P S - 1) := by
  have hδ := (abs_nonneg _).trans (h c)
  have hu : (∑ b, (∑ d, |S (d,b)|) * |P (b,c)|) ≤ cost P S - 1 := by
    rw [cost,add_sub_cancel_left]
    exact single_le_sum (f := fun z => ∑ b, (∑ d, |S (d,b)|) * |P (b,z)|)
      (fun _ _ => by positivity) (mem_univ c)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hδ)
  rw [restore,restore,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun b _ => ?_)
  rw [← sub_mul,abs_mul,← mul_assoc,← sum_sub_distrib,mul_sum]
  refine mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun d _ => ?_)) (abs_nonneg _)
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (h d) (abs_nonneg _)

theorem estimate {M : κ → κ → ℝ} {E : ℝ} (h : Prepared P S M E) (a : ι) (c : κ) :
    |restore P S (row P M a) c - row P M a c| ≤ E := by
  obtain ⟨v,hv,he⟩ := h a
  have hc := change P S _ _ he c
  rw [hv] at hc
  refine (abs_sub_le _ (v c) _).trans ((add_le_add hc
    ((abs_sub_comm ..).trans_le (he c))).trans_eq ?_)
  rw [mul_sub,mul_one,sub_add_cancel,div_mul_cancel₀ _ (cost_pos P S).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
