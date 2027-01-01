module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Interleave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Reverse

/-! Exact terminal factorization for two independent sets of registered letters, before the merged exterior test is applied. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested swap)
open Acceleration.Start (Channel damp width_step width_lower width_upper price_damp)
open Slot (price price_pos)

variable {κ W U V : Type} [MeasurableSpace W] [MeasurableSpace U] [MeasurableSpace V]
    {F : Frame κ} {η θ : Wide} {B C K : ℝ} {X Y Z : Finset Site}
    {n k p q : ℕ} {D : Record F W η θ B X} {E : Record F U η θ C Y}
    {R : Record F V η θ K Z} {a b : Wide}

namespace Union

open Precision.Shuffle (Preserves)

variable (D E) {A P : Type} [MeasurableSpace A] [MeasurableSpace P]
    {H : ℝ} (L : Channel W A K) (J : Channel U P H)

def endMap (n k : ℕ) := (terminal D L n k).push.toLinearMap

def jointEnd (n k : ℕ) :=
  (tensor (terminal D L n k) (terminal E J n k)).push.toLinearMap

theorem preserves (n : ℕ) :
    Preserves (combine D E n) (endMap D L n) (endMap E J n)
      (jointEnd D E L J n) (pair A P) n where
  read p q hpq x y := by
    change (tensor (terminal D L n (p+q)) (terminal E J n (p+q))).push
      (N.product (D.shift n q x) (E.shift n p y)) =
      N.product ((terminal D L n p).push x) ((terminal E J n q).push y)
    rw [tensor_product,terminal_shift D L hpq]
    conv_lhs => rw [Nat.add_comm p q,terminal_shift E J (show q+p ≤ n by omega)]

end Union
end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
