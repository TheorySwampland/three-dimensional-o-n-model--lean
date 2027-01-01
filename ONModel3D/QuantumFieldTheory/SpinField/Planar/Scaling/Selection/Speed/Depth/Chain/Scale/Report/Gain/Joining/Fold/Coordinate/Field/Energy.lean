module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Linked


public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Grade.Substitute

/-! Transport the exact full energy and its exponential without adjusting the cutoff or losing mixed input degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field

open Finset PowerSeries WordJet Marginal Reference
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Actual.Update (Layers)
open Word.Arm (Sampling)
open scoped Classical

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {i j k m n N : ℕ} (u : ∀ i, Sampling X (i+1)) (V : ℕ → X → Layers A)
    (R : FormalMultilinearSeries ℝ X X)

theorem energy_link (hV : ∀ j < k, Jet.Graded (j+1) (V j)) (x : X) (N : ℕ) (z : Word A N) :
    Grade.linked k (energySeries (change u V R k x) N z,
      fun t => energySeries (fun i => V i (Coordinate.curve k R x t)) N z) := by
  let L := (LinearMap.proj z).comp (Update.Power.extensive A N)
  refine (linked u V R k L x).congr ?_
  intro j hj
  cases j with
  | zero =>
    have h := zeros u V R k L x
    refine ⟨h.1.trans ?_,fun t => (h.2 t).trans ?_⟩
    all_goals rw [coeff_zero_eq_constantCoeff_apply,energy_zero]
  | succ j =>
    refine ⟨(left u V R k L x j).trans ?_,fun t =>
      (right u V R hV L x (show j < k from hj) t).trans ?_⟩
    all_goals
      dsimp only
      rw [energy_succ]
      rfl

theorem weight_link (hV : ∀ j < k, Jet.Graded (j+1) (V j)) (x : X) (N : ℕ) (z : Word A N) :
    Grade.linked k (Marginal.weight (change u V R k x) N z,
      fun t => Marginal.weight (fun i => V i (Coordinate.curve k R x t)) N z) :=
  (energy_link u V R hV x N z).tilt (energy_zero _ _ _) (fun _ => energy_zero _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field
end
