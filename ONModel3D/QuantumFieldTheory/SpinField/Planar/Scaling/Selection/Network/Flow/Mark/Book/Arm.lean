module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Wrap
import Mathlib.Tactic.Positivity

/-! Shrinking a local family and adding a chain applies its erasure packet to the entire old state, including all of the previous cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J)

variable [Fintype κ] (D : Module.End J (κ → J)) (F : Frame κ)

open Letter.Period.Magnetic.Short (lens lens_val)
open Slot (ValidLocal Local shrinkBy)
open QFTInfra.Foundation (radius)

variable {F L} {r : J} {w : Family} {u γ : ℝ} {η : Wide}

omit [Fintype κ] in
theorem enclosed (h : Fit F) (hu : u < 1/2) (hw : ValidLocal F u w) (n : ℕ) :
    ∀ i ∈ Tree.nodes (shrinkBy (Slot.scale F (n+2)) w),
      Within F.protect F.ratio.val i (.inr (0,Slot.scale F (n+1),n)) := by
  intro i hi
  obtain ⟨j,rfl⟩ := Tree.mem_nodes.mp hi
  let a := Slot.scale F (n+2)
  have hB : 0 < F.ratio.val := F.ratio.property
  change radius ((Item.scale a (w.2 j)).center - 0) +
      F.protect * (Item.scale a (w.2 j)).last F.ratio.val < (Slot.scale F (n+1)).val / F.protect
  rw [sub_zero,Item.center_scale,Item.last_scale,Stress.Geometry.radius_smul a.property.le,
    mul_left_comm F.protect,← mul_add]
  refine (mul_lt_mul_of_pos_left (hw.unit h.one hu j) a.property).trans_le ?_
  unfold a
  rw [mul_one,Slot.scale_val,Slot.scale_val,pow_succ,mul_inv,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ h.pos h.ratio_ge) (by positivity)

variable (L)

theorem arm_packet (h : Fit F) (hu : u < 1/2) (hw : ValidLocal F u w) (n : ℕ) :
    b.state L D F (Slot.arm F n w) = b.packet L D F.ratio (0,Slot.scale F n)
      (b.state L D F (shrinkBy (Slot.scale F (n+1)) w)) n := by
  have hv := b.evaluates L D h (Slot.legal_arm h hu hw n)
  have hi := b.evaluates L D h (w := shrinkBy (Slot.scale F (n+1)) w)
    ((legal_scale _ _).mpr hw.1)
  rw [Slot.arm,Tree.nodes_join] at hv
  cases n with
  | zero =>
    rw [Tree.nodes_ring_zero,Finset.empty_union] at hv
    exact hv.unique hi h.one F.ratio_ge
  | succ n =>
    rw [Tree.nodes_ring_succ] at hv
    exact Tree.wrapped h.one F.ratio_ge (enclosed h hu hw n) hi hv

variable {b D L}

theorem arm (he : F.ends = b.ends) (hd : ∀ y, gram F L (D y) = y)
    (hc : Dilates (moment L) F.ratio r) (h : Fit F) (hu : u < 1/2)
    (hw : ValidLocal F u w) (n : ℕ) :
    b.state L D F (Slot.arm F n w) = (panel F L D hd).marked n (b.state L D F w) := by
  rw [b.arm_packet L D h hu hw,scale_lens,scale_lens,b.shrink D h hc hw.1]
  exact packet_lens he hd hc _ n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
