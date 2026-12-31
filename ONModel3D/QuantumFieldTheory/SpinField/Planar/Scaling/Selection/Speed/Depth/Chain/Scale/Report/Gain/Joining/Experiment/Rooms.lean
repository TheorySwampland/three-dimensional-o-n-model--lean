module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Scale

/-! Covering a finite box in the original chart guarantees room for all
its descendants after any number of lower extensions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter
open Recovery.Layer.Band.Tree (child child_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile index_mem)
open scoped Classical

namespace Layout

variable {m i n k : ℕ} {z : Site} (L : Layout m)

open Recovery.Layer.Band.Tree (combine offset index_iff)

theorem reach_succ (m k n : ℕ) : reach m (k+1) n = combine (reach m k n) m := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [reach,ih (combine n m)]
    rfl

theorem contains (k : ℕ) (hr : box n ⊆ L.leaf) :
    box (reach m k n) ⊆ (L.grow k).leaf := by
  induction k with
  | zero => exact hr
  | succ k ih =>
    rw [reach_succ]
    intro x hx
    have hy := ih (index_iff.mpr hx)
    exact mem_biUnion.mpr ⟨_,hy,index_mem 0 m x⟩

theorem factor {ℓ : ℕ} {x : Site} (hx : x ∈ box (combine (combine n m) ℓ)) :
    ∃ z ∈ box n, ∃ d : ↥(box m), x ∈ tile 0 ℓ (child m z d) := by
  have h₁ := index_iff.mpr hx
  refine ⟨index 0 m (index 0 ℓ x),index_iff.mpr h₁,offset m (index 0 ℓ x),?_⟩
  rw [mem_tile]
  exact (add_sub_cancel _ _).symm

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
