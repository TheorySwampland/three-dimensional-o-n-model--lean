module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Tensor

/-! Extract the product of the independent marking probabilities before applying the forest test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Network Network.Flow Acceleration Turn Finset
open Acceleration.Support (Space)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {m a : ℕ}
    {T S : Finset (Finset Site)} {Y : Finset Site}
    (g : Acceleration.Cluster.Scheme F u r H δ m a) (η : Wide) (q : ℝ) (x : Bundle.Pair F u r)

def merged (i : ↥(Draw.choices m H S Y)) : Space F u r Y :=
  let hi := (Draw.mem_choices.mp i.property).2
  cast (congrArg (Space F u r) hi.2) (Draw.merge g η hi.1.1 i.val.2 q (fun _ => x))

theorem selected_eq (i : ↥(Draw.choices m H S Y)) :
    Draw.selected g η q x i = Draw.price i.val.1 • merged g η q x i := rfl

theorem tensor_cost (S : Finset (Finset Site)) (e : Fin T.card ≃ ↥T)
    (f : ContinuousMultilinearMap ℝ (fun i => Space F u r (e i).val) ℝ) :
    f (fun i => ∑ c : ↥(Draw.choices m H S (e i).val), Draw.selected g η q x c) =
      ∑ c : Draw.Choice m H S T, Draw.cost c * f (fun i => merged g η q x (c (e i))) := by
  rw [tensor g η q x S e]
  refine sum_congr rfl fun c _ => ?_
  simp only [selected_eq]
  rw [f.map_smul_univ,smul_eq_mul,Draw.cost]
  exact congrArg (· * _) (Equiv.prod_comp e (fun Y => Draw.price (c Y).val.1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
