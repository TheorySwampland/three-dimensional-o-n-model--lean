module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rooms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Area

/-! The original planar coverage lifts to the entire expanded chart,
including every newly inserted daughter layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter
open Recovery.Layer.Band.Tree (child child_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile index_mem)
open scoped Classical

namespace Layout

variable {m i n k : ℕ} {z : Site} (L : Layout m)

open Recovery.Layer.Band.Tree (index_iff)

theorem deeper_area (h : L.Area i n) : L.deeper.Area (i+1) n := by
  induction i generalizing n with
  | zero =>
    refine ⟨fun z hz => ⟨L.succ_iff.mpr (h.root hz),fun _ => rfl⟩,?_⟩
    intro x hx
    have hz := h (index_iff.mpr hx)
    exact mem_biUnion.mpr ⟨_,hz,index_mem 0 m x⟩
  | succ i ih =>
    exact ⟨fun z hz => ⟨L.succ_iff.mpr (h.1 z hz).1,(h.1 z hz).2⟩,ih h.2⟩

theorem grow_area (h : L.Area i n) (k : ℕ) : (L.grow k).Area (k+i) n := by
  induction k with
  | zero => rw [Nat.zero_add]; exact h
  | succ k ih =>
    rw [Nat.succ_add]
    exact deeper_area _ ih

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
