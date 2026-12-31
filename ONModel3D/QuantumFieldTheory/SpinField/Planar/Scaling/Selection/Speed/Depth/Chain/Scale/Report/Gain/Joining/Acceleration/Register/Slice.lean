module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Sorted

/-! Relate the two sums over all choices of a fixed
number of active sites by an explicit equivalence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register

open Filter
open scoped Topology

open Finset
open scoped Classical
variable {X Y : Finset Site} {l : ℕ} {z : Site}

theorem shift_subset (z : Site) (h : X ⊆ Y) : shift z X ⊆ shift z Y := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_shift.mp hy
  exact add_mem.mpr (h hx)

def slice (e : shift z X = Y) (l : ℕ) : ↥(X.powersetCard l) ≃ ↥(Y.powersetCard l) where
  toFun U := ⟨shift z U.val,mem_powersetCard.mpr
    ⟨e ▸ shift_subset z (mem_powersetCard.mp U.property).1,
      (shift_card z _).trans (mem_powersetCard.mp U.property).2⟩⟩
  invFun U := ⟨shift (-z) U.val,mem_powersetCard.mpr
    ⟨by
      have ht := shift_subset (-z) (mem_powersetCard.mp U.property).1
      exact ht.trans (by rw [← e,shift_cancel]),
      (shift_card (-z) _).trans (mem_powersetCard.mp U.property).2⟩⟩
  left_inv U := Subtype.ext (shift_cancel z U.val)
  right_inv U := Subtype.ext (by simpa only [neg_neg] using shift_cancel (-z) U.val)

theorem slice_apply (e : shift z X = Y) (l : ℕ) (U : ↥(X.powersetCard l)) :
    (slice e l U).val = shift z U.val := rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
