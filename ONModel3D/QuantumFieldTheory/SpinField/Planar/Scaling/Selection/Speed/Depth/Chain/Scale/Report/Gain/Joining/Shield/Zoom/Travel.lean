module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Trace a true attachment back to a reserved position using only the
edges paid for at occupied levels. Passing through an empty level
creates no additional motion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Shield.Lattice (Space)
open Frontier.Letter (Forest Length)

variable {M : Type} {F : Forest M} {a : ℕ → ℕ} {L n j J : ℕ}
    {r b C : ℝ} {x : Space} {e : M}

def active (a : ℕ → ℕ) (n : ℕ) := ∑ j ∈ range n, if a j = 0 then 0 else j+1

theorem active_bound (hj : j < n) (ha : 0 < a j) : j+1 ≤ active a n := by
  have he := single_le_sum (f := fun l => if a l = 0 then 0 else l+1)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
  rwa [ite_eq_right ha.ne'] at he

theorem move (h : Length F a L) (hr : 0 < r) (hb : 1 ≤ b)
    (hu : ∀ j < n, h.scale j ≤ r*b^j)
    (hj : ∀ j < n, 0 < a j → j ≤ J) :
    F.total n ≤ (L:ℝ)^2 * (∑ j ∈ range n, (a j:ℝ)) * (r*b^J) := by
  have he : ∀ e ∈ F.past n, F.length e ≤ (L:ℝ)*(r*b^J) := by
    intro e he
    obtain ⟨he,hn⟩ := mem_filter.mp he
    have ht : e ∈ F.present (F.birth e) := mem_filter.mpr ⟨he,rfl⟩
    have ha : 0 < a (F.birth e) := by
      have hp := (card_pos.mpr ⟨e,ht⟩).trans_le (h.count _)
      exact Nat.pos_of_ne_zero fun he => by rw [he,mul_zero] at hp; omega
    exact (h.short _ _ ht).trans (mul_le_mul_of_nonneg_left
      ((hu _ hn).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (hj _ hn ha)) hr.le))
        (Nat.cast_nonneg _))
  have hm : ((F.past n).card:ℝ) ≤ (L:ℝ) * ∑ j ∈ range n, (a j:ℝ) := by
    exact_mod_cast h.count_past n
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (L:ℝ)*(r*b^J))).trans_eq (by ring)

theorem travel (hr : ∀ m, F.birth m < n → m ∉ F.event → dist (F.pos m) x ≤ C)
    (he : F.birth e < n) : dist (F.pos e) x ≤ C + F.total n := by
  have hu := F.telescope n (fun m => dist (F.pos m) x - C)
    (fun m hm hx => sub_nonpos.mpr (hr m hm hx)) e he
  rw [add_comm,← sub_le_iff_le_add]
  refine hu.trans (sum_le_sum fun y _ => max_le dist_nonneg ?_)
  unfold Forest.length
  linarith only [dist_triangle (F.pos y) (F.pos (F.parent y)) x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
