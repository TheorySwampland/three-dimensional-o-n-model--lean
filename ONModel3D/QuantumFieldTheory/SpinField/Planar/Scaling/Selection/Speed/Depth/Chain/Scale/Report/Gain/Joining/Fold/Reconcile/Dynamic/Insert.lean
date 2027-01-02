module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Dilate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Wrap
import Mathlib.Tactic.Linarith

/-! The high template has no descendants in the chain. Shrinking the whole drawing preserves this fact without comparing different measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Dynamic

open Network Network.Flow Network.Flow.Mark Finset
open Critical (Spacing)
open Flow.Mark.Tree (nodes mem_nodes nodes_join nodes_scale within_scale)
open Flow.Slot (shrinkBy)
open scoped Classical

variable {A B : ℝ} {v w : Flow.Family} {q : Sphere} {n : ℕ}

theorem clear (hA : 1 ≤ A) (hB : 1 ≤ B) (h : Scene A B q n v w) :
    Flow.Mark.Tree.Insertion A B (nodes v) (nodes (Flow.join (ring q n) w)) (fun _ => False) := by
  constructor
  · have hd := (h.from_ring.left h.apart.swap).swap
    apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨i,rfl⟩ := mem_nodes.mp hz
    obtain ⟨j,hj⟩ := mem_nodes.mp hy
    have he := hd i j
    rw [hj] at he
    exact Flow.Mark.Tree.free_irrefl hA hB _ he
  · intro z hz y hy
    rw [nodes_join,mem_union] at hy
    rcases hy with hy|hy
    · obtain ⟨i,rfl⟩ := mem_nodes.mp hz
      cases n with
      | zero => rw [Flow.Mark.Tree.nodes_ring_zero] at hy; exact (notMem_empty _ hy).elim
      | succ n =>
        rw [Flow.Mark.Tree.nodes_ring_succ,mem_singleton] at hy
        subst y
        have hu := h.upper (Nat.succ_ne_zero n) i
        have h₀ : q.2.val / A ≤ A * (q.2.val * B^n) :=
          (div_le_self q.2.property.le hA).trans
            ((le_mul_of_one_le_right q.2.property.le (one_le_pow₀ hB)).trans
              (le_mul_of_one_le_left
                (mul_pos q.2.property (pow_pos (zero_lt_one.trans_le hB) _)).le hA))
        have hp := mul_pos (zero_lt_one.trans_le hA) ((v.2 i).last_pos hB)
        change ¬ QFTInfra.Foundation.radius ((v.2 i).center - q.1) + A * (v.2 i).last B < q.2.val / A
        rw [Nat.add_sub_cancel] at hu
        linarith only [hu,h₀,hp]
    exact Flow.Mark.Tree.no_inside hA hB h.inside z y hy
  · intro z hz y _
    exact iff_false_intro (Flow.Mark.Tree.no_inside hA hB h.outside y z hz)

theorem shrunk (a : Spacing) (h : Flow.Mark.Tree.Insertion A B (nodes v) (nodes w)
    (fun _ => False)) :
    Flow.Mark.Tree.Insertion A B (nodes (shrinkBy a v)) (nodes (shrinkBy a w))
      (fun _ => False) := by
  rw [nodes_scale,nodes_scale]
  constructor
  · apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,he⟩ := mem_image.mp hy
    exact disjoint_left.mp h.separate hi ((Flow.Mark.Tree.scale_injective a he) ▸ hj)
  · intro z hz y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [within_scale]
    exact h.outer i hi j hj
  · intro z hz y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [within_scale]
    exact h.inner i hi j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Dynamic
end
