module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Row
import Mathlib.Tactic.Ring

/-! Sum the occupied integral rows by doubling. The residual charge at
a row pays twice the number of disjoint full steps at the next row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Shield.Lattice (Space axis axis_dist lattice_gap packing size size_pos size_later point)
open Frontier.Letter.Physical.Ancestor (names)
open Stress.Fixed.Construction.Mesh.Root.Block (index width width_pos)

variable {m N ℓ b j q h : ℕ} {r s : ℝ} {f : ℕ → Space} {x : Space}
    {L : Experiment.Layout m} {S : Finset L.Index}

theorem residual (hm : 0 < m) (q : ℕ) :
    2*(h / width m^(q+1)) ≤ h / width m^q := by
  rw [pow_succ,← Nat.div_div_eq_div_mul,mul_comm]
  exact (Nat.mul_le_mul_left _ (show 2 ≤ width m by unfold width; omega)).trans
    (Nat.div_mul_le_self _ _)

theorem new_row (q : ℕ) :
    (names L ℓ (q+1) S).card ≤ (names L ℓ q S).card + (row L ℓ (q+1) S).card := by
  have hu : names L ℓ (q+1) S ⊆ names L ℓ q S ∪
      (row L ℓ (q+1) S).image (Prod.mk (q+1)) := by
    intro y hy
    obtain ⟨x,hx,hh⟩ := mem_biUnion.mp hy
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hh
    obtain ⟨ha,hb⟩ := mem_Icc.mp hl
    rcases Nat.eq_or_lt_of_le hb with rfl|h
    · exact mem_union_right _ (mem_image.mpr ⟨_,mem_image.mpr ⟨x,hx,rfl⟩,rfl⟩)
    exact mem_union_left _ (mem_biUnion.mpr
      ⟨x,hx,mem_image.mpr ⟨l,mem_Icc.mpr ⟨ha,Nat.le_of_lt_succ h⟩,rfl⟩⟩)
  exact (card_le_card hu).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

theorem lift_count (hm : 0 < m) (hr : 0 < r) (hw : Follows L ℓ N b S h r) (q : ℕ) :
    (names L ℓ (b+q) S).card ≤
      (names L ℓ b S).card + (2*h+q)*packingFee r := by
  suffices (names L ℓ (b+q) S).card + 2*(h / width m^q)*packingFee r ≤
      (names L ℓ b S).card + (2*h+q)*packingFee r from (Nat.le_add_right ..).trans this
  induction q with
  | zero => simp
  | succ q ih =>
    have hq := new_row (L := L) (ℓ := ℓ) (S := S) (b+q)
    have hi := row_count hr hw (q+1)
    rw [Nat.add_assoc b q 1] at hq
    have hd := Nat.mul_le_mul_right (packingFee r) (residual (h := h) hm q)
    rw [Nat.add_mul,one_mul] at hi
    rw [Nat.mul_assoc] at hd
    rw [Nat.mul_assoc] at ih
    rw [Nat.mul_assoc,show 2*h+(q+1) = (2*h+q)+1 by omega,Nat.add_mul,one_mul]
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
