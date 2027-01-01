module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Parallel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Compatible

/-! The same subdivision works for both components. Before interleaving, each carries the cost of every step taken by the other. -/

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

variable (D E)

def combine (n p q : ℕ) : N W →ₗ[ℝ] N U →ₗ[ℝ] N (W × U) where
  toFun x := ((N.product (D.shift n q x)).comp (E.shift n p)).toLinearMap
  map_add' x y := by
    ext1 z
    change N.product (D.shift n q (x+y)) _ = N.product _ _ + N.product _ _
    rw [map_add,map_add,_root_.add_apply]
  map_smul' c x := by
    ext1 y
    change N.product (D.shift n q (c • x)) _ = c • N.product _ _
    rw [map_smul,map_smul,_root_.smul_apply]

theorem combine_eval (n p q : ℕ) (x : N W) (y : N U) :
    combine D E n p q x y = N.product (D.shift n q x) (E.shift n p y) := rfl

theorem compatible (hd : D.closed) (he : E.closed) (n : ℕ) :
    Precision.Shuffle.Compatible n (D.operation n) (E.operation n)
      (parallel D E n) (combine D E n) where
  left := by
    intro p q _ x y
    rw [combine_eval,combine_eval,relax,shift_pass]
    exact congrArg₂ (fun v w => N.product v w) (D.pass_shift n q x) rfl
  right := by
    intro p q _ x y
    rw [combine_eval,combine_eval,relax,shift_pass]
    exact congrArg₂ (fun v w => N.product v w) rfl (E.pass_shift n p y)
  insert := by
    intro p q hk i x y
    rw [combine_eval,combine_eval,combine_eval,visit _ _ hk,shift_pass,shift_pass,
      D.shift_insert hd hk,E.shift_insert he (show q+p < n by omega),Nat.add_comm q p]

end Union
end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
