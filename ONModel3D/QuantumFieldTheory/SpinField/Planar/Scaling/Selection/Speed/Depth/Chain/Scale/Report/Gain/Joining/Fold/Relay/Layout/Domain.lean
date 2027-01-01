module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Placement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use one box for all centers and rings on this arm. A fixed
multiple of the last physical radius fits eventually, and the extra
factor j is still affordable in the exponential size allowance. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical Reference Real
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open TreeJet.Layout (Room cell reach outer hub budget)
open scoped Classical

variable {m N j d B : ℕ} {p : Site}

theorem size_bound (hB : budget m N ≤ B) : (size m j : ℝ) ≤ exp (B*(j:ℝ)) := by
  have h : (1:ℝ) + width m ≤ B := by
    exact_mod_cast (show 1+width m ≤ B by unfold budget at hB; omega)
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))
  rw [add_mul,one_mul,mul_comm (width m:ℝ),exp_add,exp_natCast_mul,size,Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ((le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp _)) j) (by positivity) (exp_pos _).le

theorem domain_bound (hB : budget m N ≤ B) :
    domain m j ⊆ box ⌈exp (B*(j:ℝ))⌉₊ :=
  Critical.Cut.box_subset (Nat.cast_le.mp ((size_bound hB).trans (Nat.le_ceil _)))

namespace Placed

variable (h : Placed m N j d p)

include h

theorem window : TreeJet.Layout.outer m (j^N) d p ⊆ domain m j := by
  intro x hx
  apply mem_box_norm.mpr
  exact (norm_le_norm_sub_add x p).trans ((add_le_add (h.room.limit hx) le_rfl).trans
    (by rw [add_comm]; exact (add_le_add le_rfl (half_le_self (Nat.cast_nonneg d))).trans h.bound))

theorem parameters (hB : budget m N ≤ B) :
    (TreeJet.Layout.reach m (j^N) d:ℝ) ≤ exp (B*(j:ℝ)) ∧
    ‖TreeJet.Layout.origin m (j^N) d p‖ ≤ exp (B*(j:ℝ)) := by
  have he := size_bound (j := j) hB
  constructor
  · apply le_trans _ he
    have hh := (Room.scale (m := m) (j := j^N) (d := d)).1
    have hf := Nat.le_mul_of_pos_right (TreeJet.Layout.reach m (j^N) d) (width_pos (TreeJet.Layout.cell m (j^N) d))
    exact Nat.cast_le.mpr ((show TreeJet.Layout.reach m (j^N) d ≤ d by omega).trans h.limit)
  have hc : TreeJet.Layout.hub m (j^N) d p ∈ TreeJet.Layout.outer m (j^N) d p :=
    (Block.mem_move_box _ _ _).mpr (by rw [sub_self,norm_zero]; positivity)
  let w := TreeJet.Layout.cell m (j^N) d
  have hg := Block.center_dist 0 w (TreeJet.Layout.origin m (j^N) d p) 0
  rw [show center 0 w 0 = 0 by simp [center],dist_zero_right,sub_zero] at hg
  exact (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.mpr (width_pos w))).trans
    (hg.ge.trans ((mem_box_norm.mp (h.window hc)).trans he))

end Placed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
