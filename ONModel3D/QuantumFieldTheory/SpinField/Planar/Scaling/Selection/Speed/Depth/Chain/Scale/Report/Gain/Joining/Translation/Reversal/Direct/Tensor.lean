module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Choices

/-! Expand the physical product over positions exactly once for each independent choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Network Network.Flow Acceleration Turn Finset
open Acceleration.Support (Space)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {m a : ℕ}
    {T : Finset (Finset Site)}

theorem tensor (g : Acceleration.Cluster.Scheme F u r H δ m a) (η : Wide) (q : ℝ)
    (x : Bundle.Pair F u r) (S : Finset (Finset Site)) (e : Fin T.card ≃ ↥T)
    (f : ContinuousMultilinearMap ℝ (fun i => Space F u r (e i).val) ℝ) :
    f (fun i => ∑ c : ↥(Draw.choices m H S (e i).val), Draw.selected g η q x c) =
      ∑ c : Draw.Choice m H S T, f (fun i => Draw.selected g η q x (c (e i))) := by
  let P := fun Y : ↥T => ↥(Draw.choices m H S Y.val)
  rw [f.map_sum (α := fun i => P (e i)) (fun _ => Draw.selected g η q x)]
  symm
  refine Fintype.sum_equiv (Equiv.piCongrLeft P e).symm _ _ fun c => ?_
  simp only [Equiv.piCongrLeft_symm_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
