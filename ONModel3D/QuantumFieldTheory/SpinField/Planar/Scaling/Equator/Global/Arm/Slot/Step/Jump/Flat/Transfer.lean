module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Compare
import Mathlib.Tactic.Linarith

/-! # Changing the side of a finite part of the buffer

Observe the old test together with the part to be reassigned.
Reading the reassigned sites in two groups lets the main test
use either partition of this part. The surcharge is its price
with neither group given in advance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {X Q H G A B : Set ℂ}

theorem insert_price (hs : Submodular S)
    (hx : Sweep.Window X) (hh : Sweep.Window H) (hg : Sweep.Window G)
    (ha : Sweep.Window A) (hb : Sweep.Window B)
    (hxa : Disjoint X A) (hxb : Disjoint X B)
    (hd : Disjoint A B) (hag : Disjoint A G) (hbh : Disjoint B H) :
    price S (X ∪ (A ∪ B)) H G ≤ price S X (H ∪ A) (G ∪ B) + price S (A ∪ B) H G := by
  have h₁ : price S A H (G ∪ (X ∪ B)) ≤ price S A H (G ∪ B) :=
    add_le_add le_rfl (forward hs ha (hg.union hb) (hg.union (hx.union hb))
      (union_subset_union_right _ subset_union_right) (by grind))
  have h₂ : price S B (H ∪ A ∪ X) G ≤ price S B (H ∪ A) G :=
    add_le_add (forward hs hb (hh.union ha) ((hh.union ha).union hx)
      subset_union_left (by grind)) le_rfl
  rw [show X ∪ (A ∪ B) = A ∪ (X ∪ B) by grind,append,append,append]
  linarith only [h₁,h₂]

theorem transfer (hs : Submodular S) (he : ExteriorMonotone S)
    (hx : Sweep.Window X) (hq : Sweep.Window Q) (hh : Sweep.Window H) (hg : Sweep.Window G)
    (ha : Sweep.Window A) (hb : Sweep.Window B)
    (hxh : Disjoint X H) (hxg : Disjoint X G) (hd : Disjoint H G)
    (hc : Q ⊆ H ∪ G) (heq : Q = A ∪ B) (hab : Disjoint A B) :
    price S X H G ≤ price S X ((H \ Q) ∪ A) ((G \ Q) ∪ B) +
      price S Q (H \ Q) (G \ Q) := by
  have h := compare hs he hx (hx.union hq) hh hg (hh.sdiff hq) (hg.sdiff hq)
    hxh hxg hd (by grind) (by grind) subset_union_left (by grind) sdiff_subset sdiff_subset
  have hq' := (disjoint_union_right.mpr ⟨hxh,hxg⟩).mono_right hc
  subst Q
  exact h.trans (insert_price hs hx (hh.sdiff hq) (hg.sdiff hq) ha hb
    (hq'.mono_right subset_union_left) (hq'.mono_right subset_union_right)
    hab (by grind) (by grind))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat
end
