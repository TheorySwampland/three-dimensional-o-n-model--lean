module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Nodes

/-! The restricted block is normal in every used slot. On a
disallowed root it is zero, independently of the other slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Width

open Network Network.Flow Finset Function
open Slot (Local Mass point ValidLocal)
open Letter.Period.Magnetic
open scoped Classical

variable {κ : Type} {F : Frame κ} {m M N n c : ℕ} {u v : ℝ}
    (h : Width F u v) (Y : Fan F m M N n u)
    {s : Finset (Fin n)} (hs : Span Y.bin M N 0 c s)
    (hk : Y.k ∉ s) (hm : 1 ≤ M) (hc : 1 ≤ c)
    (η : Wide) (hA : 1 ≤ F.protect)

theorem many (L : Table.Map (Local F u)) :
    Many (insert Y.k s) (fun V => Letter.Period.Magnetic.N.eval _ (h.group Y hs hk hm hc η hA V) L) := by
  constructor
  · intro V i hi
    let j := (insert Y.k s).equivFin ⟨i,hi⟩
    have he : Y.index s j = i := congrArg Subtype.val ((insert Y.k s).equivFin.symm_apply_apply _)
    have hu (x : Mass F u) : update V i x ∘ Y.index s = update (V ∘ Y.index s) j x := by
      have hh := Array.aligned (Y.index_injective s) V j x
      rwa [he] at hh
    simpa only [group,hu] using
      (h.first Y hs hk hm hc).tested η hA Y.small (V ∘ Y.index s) j L
  intro V i hi x
  have he : update V i x ∘ Y.index s = V ∘ Y.index s := by
    funext j
    have hn : Y.index s j ≠ i := fun e => hi (e ▸ Y.index_mem s j)
    rw [comp_apply,update_of_ne hn,comp_apply]
  rw [group,group,he]

theorem group_point (x : Fin n → Local F u) :
    h.group Y hs hk hm hc η hA (fun i => point η (x i)) =
      if ValidLocal F v (x Y.k).val then point η (h.block Y hs hk hm hc x) else 0 := by
  have ht := (h.first Y hs hk hm hc).product_point η hA Y.small (x ∘ Y.index s)
  rw [h.allowed Y hs hk hm hc x] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Width
end
