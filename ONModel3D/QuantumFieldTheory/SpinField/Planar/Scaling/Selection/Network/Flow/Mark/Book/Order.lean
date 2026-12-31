module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Level

/-! A bridge in the original ordering has the same items as an outer template and an arm, after one common shrink. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Critical (Spacing)
open Letter.Period.Magnetic.Short (lens lens_val lens_zero)
open Slot (Placement shrinkBy)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u : ℝ}

theorem legal_bridge (h : Fit F) (i j : Fin F.ends.count) (n : ℕ) :
    Legal F.protect F.ratio.val (F.bridge i j n).2 := by
  cases n with
  | zero => exact h.pair i j
  | succ n => rw [Frame.bridge_succ]; exact (h.ladder_scene i j n).front

theorem tuned_bridge (p : Placement F u) (i j : Fin F.ends.count) (n : ℕ) :
    F.Tuned (F.bridge i j n) := by
  have hl := (p.localWord j).2.1
  cases n with
  | zero => exact Slot.tuned_join F (Slot.tuned_template F _ p.lattice) hl
  | succ n =>
    rw [Frame.bridge_succ]
    refine Slot.tuned_join F (Slot.tuned_join F ?_ ?_) hl
    · cases n with
      | zero => exact fun i => Fin.elim0 i
      | succ n =>
        intro k
        exact Slot.tuned_of_power F (p := (F.long : ℤ)) (zpow_natCast _ _).symm
    obtain ⟨m,hm⟩ := p.lattice
    intro k
    refine Slot.tuned_of_power F (p := m + ((F.long*(n+1) : ℕ) : ℤ)) ?_
    change F.ends.unit.val * (F.summit F.ratio n).val = _
    rw [hm,Frame.summit_ratio,zpow_add₀ F.period_pos.ne',zpow_natCast,pow_mul]
    rfl

theorem ring_scale (B : Spacing) (n : ℕ) :
    shrinkBy (lens B (n+1)) (ring (0,B) n) = ring (0,lens B n) n := by
  have he : lens B (n+1) * B = lens B n := by
    refine Subtype.ext ?_
    rw [spacing_mul,lens_val,pow_succ,mul_assoc,inv_mul_cancel₀ B.property.ne',mul_one,lens_val]
  cases n with
  | zero => exact Sigma.ext rfl (heq_of_eq (funext fun i => Fin.elim0 i))
  | succ n =>
    refine Sigma.ext rfl (heq_of_eq (funext fun _ => ?_))
    exact congrArg Sum.inr (Prod.ext (smul_zero _) (Prod.ext he rfl))

theorem top_scale (F : Frame κ) (i : Fin F.ends.count) (n : ℕ) :
    shrinkBy (lens F.ratio (n+1)) (F.topWord i (F.summit F.ratio n)) =
      F.topWord i Frame.unit.2 := by
  have he : motion (lens F.ratio (n+1)) (0,F.summit F.ratio n) = Frame.unit := by
    refine Prod.ext (smul_zero _) (Subtype.ext ?_)
    change (lens F.ratio (n+1)).val * (F.summit F.ratio n).val = 1
    rw [lens_val,Frame.summit_ratio,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ F.ratio.property.ne')]
  rw [Frame.topWord,motion_pattern,he]
  rfl

theorem nodes_bridge (F : Frame κ) (i j : Fin F.ends.count) (n : ℕ) :
    Tree.nodes (shrinkBy (lens F.ratio n) (F.bridge i j n)) =
      Tree.nodes (join (F.topWord i Frame.unit.2) (enter F n (F.lowWord j))) := by
  cases n with
  | zero =>
    have he : shrinkBy (lens F.ratio 0) (F.bridge i j 0) = F.bridge i j 0 := by
      rw [lens_zero]
      exact Sigma.ext rfl (heq_of_eq (funext fun k => scale_one one_pos _))
    rw [he,Frame.bridge_zero]
    rfl
  | succ n =>
    rw [Frame.bridge_succ,scale_join,scale_join,ring_scale,top_scale,enter,Slot.arm,
      scale_lens,scale_lens,Tree.nodes_join,Tree.nodes_join,Tree.nodes_join,Tree.nodes_join]
    rw [Finset.union_comm (Tree.nodes (ring _ _)),Finset.union_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
