module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Weighted

/-! Each step in the reversed history is linear in the entire initial row, including its original degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Shuffle (advance splitAt)
open scoped Classical
variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site}
    (D : Record F W η θ B X)

theorem history_add (x y : ℕ → N W) (n l k j : ℕ) :
    D.history (x+y) n l k j = D.history x n l k j + D.history y n l k j := by
  induction k generalizing j with
  | zero => simp only [history,Pi.add_apply]; split <;> simp
  | succ k ih =>
    rw [history,history,history,Precision.Shuffle.advance,Precision.Shuffle.advance,Precision.Shuffle.advance]
    simp only [splitAt,ih,map_add,smul_add,sum_add_distrib]
    exact add_add_add_comm _ _ _ _

theorem history_smul (x : ℕ → N W) (c : ℝ) (n l k j : ℕ) :
    D.history (c • x) n l k j = c • D.history x n l k j := by
  induction k generalizing j with
  | zero => simp only [history,Pi.smul_apply,smul_ite,smul_zero]
  | succ k ih =>
    rw [history,history,Precision.Shuffle.advance,Precision.Shuffle.advance]
    simp only [splitAt,ih,map_smul,smul_add,smul_sum]
    exact congrArg (· + _) (smul_comm _ _ _)

def activateLinear (sites : W → Finset Site) (hs : Measurable sites) (Y : Finset Site)
    (n : ℕ) : (ℕ → N W) →ₗ[ℝ] N W where
  toFun x := D.activation x sites hs Y n
  map_add' x y := by
    simp only [activation,reverse,Precision.Shuffle.coefficient,Precision.Shuffle.final,
      Precision.Shuffle.evaluate,splitAt,history_add,one_pow,one_smul,map_add,smul_add,sum_add_distrib]
  map_smul' c x := by
    change part sites hs Y (D.reverse (c • x) n) = c • part sites hs Y (D.reverse x n)
    rw [← map_smul]
    refine congrArg (part sites hs Y) ?_
    simp only [reverse,Precision.Shuffle.coefficient,Precision.Shuffle.final,
      Precision.Shuffle.evaluate,splitAt,history_smul,one_pow,one_smul,map_smul,smul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
