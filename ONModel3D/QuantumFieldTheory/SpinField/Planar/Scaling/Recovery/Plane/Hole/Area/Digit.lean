module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Stage
import Mathlib.Tactic.Ring

/-! At a fixed cube size, the digit conditional information of a hole
and its exterior tends to the true-angle conditional information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Area

open Filter Finset UniqueCFT.Entropy
open scoped Topology
open Scaling.Equator
open Plane (block data layer sample)
open Prior (flat)
open Prior.Square (shannon)

theorem digits_limit {n : ℕ} {Y Z : Finset Sweep.Site}
    (hy : Y ⊆ layer n) (hz : Z ⊆ layer n) (hYZ : Disjoint Y Z) :
    Tendsto (fun k => UniqueCFT.Entropy.cmi (shannon (data (sample n)))
      (block k Y) (block k Z) (block k (layer n) \ (block k Y ∪ block k Z))) atTop
      (𝓝 (Prior.cmi (sample n) (flat Z) (flat Y) (flat (layer n \ (Y ∪ Z))))) := by
  let B := layer n \ (Y ∪ Z)
  have hb : B ⊆ layer n := sdiff_subset
  have hd : Disjoint (Z ∪ Y) B := by
    rw [Finset.union_comm Z Y]
    exact disjoint_sdiff_self_right
  have hall : Z ∪ Y ∪ B ⊆ layer n := union_subset (union_subset hz hy) hb
  have hl := Prior.Square.information_limit (ν := sample n) hYZ.symm hd
    fun A ha => Prior.Square.sample_fine (Prior.Square.flat_box (ha.trans hall))
  refine hl.congr fun k => ?_
  simp only [B, Plane.block_union, Plane.block_sdiff, UniqueCFT.Entropy.cmi]
  rw [union_comm (block k Z) (block k Y)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Area
end
