module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Forest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An edge introduced at one scale contributes at every later scale.
After division by the current scale its total charge is at most the
initial normalized cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Shield.Lattice (Space)

namespace Forest

variable {M : Type} (F : Forest M)

def total (j : ℕ) := ∑ m ∈ F.past j, F.length m

theorem total_next (j : ℕ) : F.total (j+1) = F.total j + ∑ m ∈ F.present j, F.length m := by
  have he : F.past (j+1) = F.past j ∪ F.present j := by
    ext m
    simp only [past,present,mem_filter,mem_union]
    simp only [Nat.lt_succ_iff,le_iff_lt_or_eq,and_or_left]
  have hd : Disjoint (F.past j) (F.present j) := disjoint_left.mpr fun _ h₁ h₂ =>
    (ne_of_lt (mem_filter.mp h₁).2) (mem_filter.mp h₂).2
  rw [total,he,sum_union hd,total]

theorem total_nonneg (j : ℕ) : 0 ≤ F.total j :=
  sum_nonneg fun _ _ => dist_nonneg

theorem past_card (j : ℕ) : (F.past (j+1)).card = (F.past j).card + (F.present j).card := by
  have he : F.past (j+1) = F.past j ∪ F.present j := by
    ext m
    simp only [past,present,mem_filter,mem_union]
    simp only [Nat.lt_succ_iff,le_iff_lt_or_eq,and_or_left]
  rw [he,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ h₁ h₂ => (ne_of_lt (mem_filter.mp h₁).2) (mem_filter.mp h₂).2

end Forest

structure Length {M : Type} (F : Forest M) (a : ℕ → ℕ) (L : ℕ) where
  scale : ℕ → ℝ
  positive : ∀ j, 0 < scale j
  grows : ∀ j, 2*scale j ≤ scale (j+1)
  count : ∀ j, (F.present j).card ≤ L * a j
  short : ∀ j, ∀ m ∈ F.present j, F.length m ≤ L*scale j

namespace Length

variable {M : Type} {F : Forest M} {a : ℕ → ℕ} {L : ℕ} (h : Length F a L)

include h in
theorem count_past (n : ℕ) : (F.past n).card ≤ L * ∑ j ∈ range n, a j := by
  induction n with
  | zero => simp [Forest.past]
  | succ n ih =>
    rw [F.past_card,sum_range_succ,mul_add]
    exact Nat.add_le_add ih (h.count n)

def debt (j : ℕ) := F.total j / h.scale j

theorem nonneg (j : ℕ) : 0 ≤ h.debt j := div_nonneg (F.total_nonneg j) (h.positive j).le

theorem step (j : ℕ) : 2*h.debt (j+1) ≤ h.debt j + (L:ℝ)^2 * a j := by
  have hs := h.positive j
  have hb : ∑ m ∈ F.present j, F.length m ≤ (L:ℝ)^2 * a j * h.scale j := by
    refine (sum_le_sum (g := fun _ => (L:ℝ)*h.scale j) (fun m hm => h.short j m hm)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hc : ((F.present j).card:ℝ) ≤ (L:ℝ)*a j := by exact_mod_cast h.count j
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (L:ℝ)*h.scale j)).trans_eq (by ring)
  have hp : 0 ≤ h.debt j + (L:ℝ)^2 * a j := add_nonneg (h.nonneg _) (by positivity)
  rw [debt,← mul_div_assoc,div_le_iff₀ (h.positive _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.grows j) hp)
  rw [F.total_next,mul_left_comm _ 2,add_mul,debt,div_mul_cancel₀ _ hs.ne']
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (by norm_num)

theorem sum (n : ℕ) : ∑ j ∈ range n, h.debt j ≤ (L:ℝ)^2 * ∑ j ∈ range n, (a j:ℝ) := by
  suffices hx : (∑ j ∈ range n, h.debt j) + 2*h.debt n ≤ (L:ℝ)^2 * ∑ j ∈ range n, (a j:ℝ)
    from (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h.nonneg n))).trans hx
  induction n with
  | zero => simp [debt,Forest.total,Forest.past]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,mul_add]
    linarith only [ih,h.step n]

end Length

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
