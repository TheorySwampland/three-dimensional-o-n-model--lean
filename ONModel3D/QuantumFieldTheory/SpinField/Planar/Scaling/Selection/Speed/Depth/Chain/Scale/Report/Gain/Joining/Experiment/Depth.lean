module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Deeper

/-! Identify the levels and daughter maps after any finite extension.
The projection starts at the unshifted names of the priced cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter
open Recovery.Layer.Band.Tree (child child_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile index_mem)
open scoped Classical

namespace Layout

variable {m i n k : ℕ} {z : Site} (L : Layout m)

theorem node_iff (n i : ℕ) (z : Site) :
    (n+i,z) ∈ (L.grow n).nodes ↔ (i,z) ∈ L.nodes := by
  induction n with
  | zero => simp [grow]
  | succ n ih =>
    rw [Nat.succ_add]
    exact (succ_iff _).trans ih

theorem shifted (n i : ℕ) (z : Site) (d : ↥(box m)) :
    (L.grow n).down (n+i) z d = L.down i z d := by
  induction n with
  | zero => simp [grow]
  | succ n ih =>
    rw [Nat.succ_add]
    exact ih

theorem below (h : i < n) (z : Site) (d : ↥(box m)) :
    (L.grow n).down i z d = child m z d := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

theorem embedding (k : ℕ) : Extends L (L.grow (k+1)) k :=
  ⟨fun i z hz => (L.node_iff (k+1) i z).mpr hz,fun i z _ d => L.shifted (k+1) i z d⟩

theorem priced (k : ℕ) (z : Site) :
    (k+1,z) ∈ (L.grow (k+1)).nodes ↔ z ∈ L.leaf :=
  (L.node_iff (k+1) 0 z).trans (L.base z)

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
