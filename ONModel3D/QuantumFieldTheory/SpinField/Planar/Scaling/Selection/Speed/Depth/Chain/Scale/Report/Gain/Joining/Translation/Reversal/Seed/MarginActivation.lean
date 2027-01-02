module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.MarginHistory

/-! The projection onto the registered set and the full reverse sum both retain the exact lower price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow MeasureTheory
open scoped Classical
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel width_lower width_upper width_zero)
variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ b : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X) (ha : η.val < b.val) (hb : b.val < θ.val)
local notation "E" => D.tighten ha hb
open Precision.Shuffle (advance splitAt)
variable (x : ℕ → N W) (hd : D.closed)
include hd

theorem margin_reverse (n : ℕ) :
    D.lower ha.le ((E).reverse x n) = D.reverse x n := by
  simp only [reverse,Precision.Shuffle.coefficient,Precision.Shuffle.final,
    Precision.Shuffle.evaluate,splitAt,one_pow,one_smul,map_sum,map_smul]
  refine sum_congr rfl fun l _ => sum_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  rw [D.margin_exit ha hb x hd (by omega : k ≤ n)]

theorem margin_activation (sites : W → Finset Site) (hs : Measurable sites)
    (Y : Finset Site) (n : ℕ) :
    D.lower ha.le ((E).activation x sites hs Y n) = D.activation x sites hs Y n := by
  rw [activation,activation,← D.margin_reverse ha hb x hd]
  apply N.ext
  intro f
  simp only [part,lower,N.eval_push]
  refine congrArg _ (Table.ext fun p => ?_)
  simp only [N.pull_apply,id_eq]
  rw [mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
