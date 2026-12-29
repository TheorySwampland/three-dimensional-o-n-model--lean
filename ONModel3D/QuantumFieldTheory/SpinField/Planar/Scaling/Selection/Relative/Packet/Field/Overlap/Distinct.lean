module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Overlap.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Push.Network

/-! A translated test around a fine site in the central cell cannot
touch a noncentral support. The width margin is applied before summing
over any of the output sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Overlap

open Reference MeasureTheory Meet.Reading
open UniqueCFT.Report (Law)
open Finset
open scoped Classical


open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet StatisticalMechanics Stress
open Critical (mem_box_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)

variable {A : Type} [Fintype A] {r n : ℕ} {J : Channel (width r) A}

def region (J : Channel (width r) A) (n : ℕ) (u : Site) := move u (box n) ∪ J.cell

def slot (J : Channel (width r) A) (n : ℕ) (u : Site) : ↥(box n) ↪ ↥(region J n u) where
  toFun j := ⟨u+j.val,mem_union_left _ ((mem_move _ _).mpr j.property)⟩
  inj' _ _ h := Subtype.ext (add_left_cancel (congrArg Subtype.val h))

def root (J : Channel (width r) A) (n : ℕ) (u : Site) : ↥J.cell ↪ ↥(region J n u) where
  toFun j := ⟨j.val,mem_union_right _ j.property⟩
  inj' _ _ h := Subtype.ext (congrArg (fun x : ↥(region J n u) => x.val) h)

def port {S T : Finset Site} (h : J.support S ⊆ T) (l : ↥S) : ↥J.cell ↪ ↥T where
  toFun d := ⟨(J.address l d).val,h (J.address l d).property⟩
  inj' _ _ he := Subtype.ext (add_left_cancel (congrArg Subtype.val he))

theorem no_other (hc : Mixing.Interior J) {a u : ℝ}
    (hi : ∀ j ∈ J.cell, ‖j‖ + 1/2 ≤ (width r:ℝ)*a)
    (hn : 0 < a ∧ a + 2*((n:ℝ)+1)/(width r:ℝ) < u ∧ u < 1/2)
    (l : Site) (hl : l ≠ 0) (d : ↥J.cell) (i : ↥(box r)) :
    width r • l + d.val ∉ region J n i.val := by
  have hw : (0:ℝ) < width r := Nat.cast_pos.mpr (width_pos r)
  have hw' := (div_lt_iff₀ hw).mp (show 2*((n:ℝ)+1)/(width r:ℝ) < 1/2-a from
    lt_sub_iff_add_lt.mpr ((add_comm ..).trans_lt (hn.2.1.trans hn.2.2)))
  have hm : (width r:ℝ) ≤ ‖width r • l‖ := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hl
    have hu := norm_le_pi_norm (width r • l) k
    rw [Pi.smul_apply,nsmul_eq_mul,Int.norm_eq_abs,Int.cast_mul,Int.cast_natCast,abs_mul] at hu
    refine le_trans ?_ hu
    have hd : (1 : ℤ) ≤ |l k| := Int.one_le_abs (show l k ≠ 0 from hk)
    rw [abs_of_pos hw,← Int.cast_abs]
    exact le_mul_of_one_le_right hw.le (by exact_mod_cast hd)
  intro h
  have hv : ‖width r • l + d.val‖ ≤ r + (n:ℝ) := by
    rcases mem_union.mp h with h|h
    · rw [Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box] at h
      exact (norm_le_norm_sub_add _ i.val).trans
        ((add_le_add h (mem_box_norm.mp i.property)).trans_eq (add_comm ..))
    exact (mem_box_norm.mp (Terminal.cell hc ⟨_,h⟩).property).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hz := norm_sub_le (width r • l + d.val) d.val
  rw [add_sub_cancel_right] at hz
  have hy := hm.trans hz
  have he : (width r:ℝ) = 2*r+1 := by simp [width]
  linarith only [hv,hi d.val d.property,hw',hy,he,Nat.cast_nonneg (α := ℝ) n]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Overlap
end
