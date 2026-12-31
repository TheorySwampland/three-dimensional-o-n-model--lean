module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Extend

/-! Extend all original leaves together. Each lower node gets a unique
digit address, even when the upper grid uses arbitrary outer charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter
open Recovery.Layer.Band.Tree (child child_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile index_mem)
open scoped Classical

namespace Layout

variable {m i n k : ℕ} {z : Site} (L : Layout m)

def leaves := L.leaf.biUnion (tile 0 m)

def stack :=
  (L.leaves.image fun z => (0,z)) ∪ (L.nodes.image fun p => (p.1+1,p.2))

theorem zero_iff : (0,z) ∈ L.stack ↔ z ∈ L.leaves := by
  simp [stack]

theorem succ_iff : (i+1,z) ∈ L.stack ↔ (i,z) ∈ L.nodes := by
  simp [stack]

theorem child_leaf (hz : z ∈ L.leaf) (d : ↥(box m)) :
    child m z d ∈ L.leaves :=
  mem_biUnion.mpr ⟨z,hz,child_mem _ _ _⟩

def deeper : Layout m where
  region := L.region
  leaf := L.leaves
  nodes := L.stack
  base _ := L.zero_iff
  down
    | 0 => child m
    | j+1 => L.down j
  closed := by
    rintro (_|j) z hz d
    · exact L.zero_iff.mpr (L.child_leaf ((L.base _).mp (L.succ_iff.mp hz)) d)
    exact L.succ_iff.mpr (L.closed j z (L.succ_iff.mp hz) d)

theorem deeper_separate (h : L.Separate) : L.deeper.Separate := by
  rintro (_|i) z w hz hw d e he
  · change child m z d = child m w e at he
    have hu : z = w := by
      have hm := mem_tile.mp (child_mem m z d)
      rw [he,mem_tile.mp (child_mem m w e)] at hm
      exact hm.symm
    subst w
    exact ⟨rfl,Subtype.ext (add_left_cancel he)⟩
  exact h i z w (L.succ_iff.mp hz) (L.succ_iff.mp hw) d e he

def grow : ℕ → Layout m
  | 0 => L
  | n+1 => (grow n).deeper

theorem region_eq (n : ℕ) : (L.grow n).region = L.region := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem grow_separate (h : L.Separate) (n : ℕ) : (L.grow n).Separate := by
  induction n with
  | zero => exact h
  | succ _ ih => exact deeper_separate _ ih

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
