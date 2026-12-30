module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cell.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cross.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Flatten
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! When the panel width divides the lattice width, every
projection cell is a complete subcube. The normalized coefficient is
then the constant magnetic unit times the square root of the row count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cell

open MeasureTheory StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos tile)
open Recovery.Layer.Band.Tree (combine combine_assoc child child_subset width_combine)
open Recovery.Letter
open Recovery.Letter.Piece (Index Row room cell coefficient)
open scoped Classical

variable {q r g n L : ℕ} {c i : Site}

def Aligned (q r n : ℕ) : Prop := ∃ g L, q*r = width g ∧ n = combine g L

theorem Aligned.right (h : Aligned q r n) (L : ℕ) : Aligned q r (combine n L) := by
  obtain ⟨g,a,hg,rfl⟩ := h
  exact ⟨g,combine a L,hg,combine_assoc g a L⟩

theorem Aligned.left (h : Aligned q r n) (L : ℕ) : Aligned q r (combine L n) := by
  have he : combine L n = combine n L := by
    have h' := (width_combine L n).trans
      ((Nat.mul_comm _ _).trans (width_combine n L).symm)
    unfold width at h'
    omega
  rw [he]
  exact h.right _

theorem aligned {a b j : ℕ} (h : a+b ≤ j) : Aligned (3^a) (3^b) (tri j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨tri (a+b),tri k,(pow_add _ _ _).symm.trans (width_tri _).symm,tri_add _ _⟩

theorem room_digit (d : ↥(box g)) :
    room c (combine g L) i (digit g d) = tile c L (child g i d) := by
  ext x
  have h : Recovery.Letter.Piece.Inside
      (Recovery.Letter.Piece.next (digit g d)
        (Recovery.Letter.Piece.position c (combine g L) i x)) ↔
      Recovery.Letter.Piece.Inside (Recovery.Letter.Piece.position c L (child g i d) x) := by
    rw [next_child]
  refine ⟨fun hx => ?_,fun hx => Finset.mem_filter.mpr
    ⟨child_subset c L g i d hx,h.mpr (Recovery.Letter.Piece.position_inside hx)⟩⟩
  obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hx).2.exists_next (show 0 < 1 by decide)
  have hx' : x ∈ cell c (combine g L) i (digit g d,a) := Finset.mem_filter.mpr ⟨hx,ha⟩
  rw [cell_pair,room_child] at hx'
  exact (Finset.mem_filter.mp hx').1

def piece (hg : q*r = width g) (a : Row q r) : ↥(box g) :=
  (digit g).symm (Split.renameIndex hg (pairIndex q r a))

theorem tile_cell (hg : q*r = width g) (a : Row q r) :
    cell c (combine g L) i a = tile c L (child g i (piece hg a)) := by
  rw [← room_digit,piece,Equiv.apply_symm_apply,rename,room_cell]

def count (q r : ℕ) := Real.sqrt (((q*r:ℕ):ℝ)^3)

theorem count_pos (hq : 0 < q) (hr : 0 < r) : 0 < count q r :=
  Real.sqrt_pos.mpr (pow_pos (Nat.cast_pos.mpr (Nat.mul_pos hq hr)) _)

theorem unit (h : Aligned q r n) (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Row q r) :
    coefficient ν n (cell c n i a) = count q r * Bump.unit ν n 1 := by
  obtain ⟨g,L,hg,rfl⟩ := h
  have hg' : (0:ℝ) < width g := Nat.cast_pos.mpr (width_pos g)
  have hs := Real.sqrt_pos.mpr (pow_pos hg' 3)
  rw [tile_cell hg,coefficient,tile,move,Finset.card_map,box_card,count,hg,Bump.unit,width_combine]
  rw [Nat.cast_mul,mul_pow,Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg (width L)) 3)]
  change (Real.sqrt (((width L)^3:ℕ):ℝ))⁻¹ * _ = _
  rw [Nat.cast_pow,mul_inv_rev,one_mul,← mul_assoc,← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cell
end
