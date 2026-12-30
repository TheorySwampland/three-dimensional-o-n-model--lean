module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cell.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cell.Aggregate
import Mathlib.Tactic.Ring

/-! Translate a complete panel on the coarse lattice and
expand each of its rows in the original microscopic coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cell

open StatisticalMechanics Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width center tile)
open Recovery.Layer.Band.Tree (combine combine_assoc width_combine child)
open Recovery.Layer.Match.Stair (box_sum)
open Recovery.Letter.Piece (Row cell)

variable {q r n : ℕ} {x : Site}

theorem subset {a : Row q r} (h : x ∈ cell 0 n 0 a) : x ∈ box n := by
  have hx := Recovery.Letter.Piece.subset_tile h
  rw [tile,center,smul_zero,add_zero,← zero_add x,mem_move] at hx
  exact hx

theorem translate (h : Aligned q r n) (a : Row q r) (i : Site) (f : Site → ℝ) :
    ∑ x ∈ cell 0 n i a, f x = ∑ x ∈ cell 0 n 0 a, f (width n • i + x) := by
  obtain ⟨g,L,hg,rfl⟩ := h
  rw [tile_cell hg,tile_cell hg,tile,tile,move,move,sum_map,sum_map]
  refine sum_congr rfl fun d _ => congrArg f ?_
  simp [center,child,width_combine,smul_add,mul_smul]

theorem expand (h : Aligned q r n) (a : Row q r) (c i : Site) (l : ℕ) (f : Site → ℝ) :
    ∑ x ∈ cell c (combine n l) i a, f x =
      ∑ k ∈ cell 0 n 0 a, ∑ d ∈ box l, f (center (center c (combine n l) i) l k + d) := by
  obtain ⟨g,L,hg,rfl⟩ := h
  rw [combine_assoc,tile_cell hg,tile_cell hg,tile,tile,move,move,sum_map,sum_map,box_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun d _ => congrArg f ?_
  simp [center,child,width_combine,smul_add,mul_smul,add_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cell
end
