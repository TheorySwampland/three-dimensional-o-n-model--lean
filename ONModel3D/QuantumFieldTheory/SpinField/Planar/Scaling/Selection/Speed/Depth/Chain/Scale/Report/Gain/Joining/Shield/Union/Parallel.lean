module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Trade

/-! Register the support of each component separately. The physical join of the graphs can then be deferred until the terminal measurement. -/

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

def idle (n : ℕ) : Channel W W 1 where
  run w := damp F (D.loss n) (D.graph w) • N.dirac w
  test f := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac]
    exact ((Acceleration.Start.measurable_damp _ _).comp D.measured).mul (Table.measurable f)
  nonneg := zero_le_one
  cost w := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Acceleration.Start.damp_bound _ (D.loss_nonneg _) _)
      ).trans (N.norm_dirac_le _)

theorem idle_apply (n : ℕ) (x : N W) :
    (idle D n).push x = D.pass (max n X.card) x := by
  apply N.ext
  intro f
  rw [Channel.push_eval,pass,N.eval_push]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  change N.eval _ (damp F (D.loss n) (D.graph w) • N.dirac w) f = _
  rw [map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac,N.pull_apply,id_eq]
  rfl

def parallel (n : ℕ) : Acceleration.Start.Operation (N (W × U)) where
  relax _ := (tensor (idle D n) (idle E n)).push
  insert k i := if h : k < n then
    (tensor (D.channel (le_max_right n X.card) (h.trans_le (le_max_left ..)) i)
      (idle E n)).push +
    (tensor (idle D n)
      (E.channel (le_max_right n Y.card) (h.trans_le (le_max_left ..)) i)).push
    else 0

theorem relax (n k : ℕ) (x : N W) (y : N U) :
    (parallel D E n).relax k (N.product x y) =
      N.product (D.pass (max n X.card) x) (E.pass (max n Y.card) y) := by
  rw [parallel,tensor_product,idle_apply,idle_apply]

theorem visit (hk : k < n) (i : ℕ) (x : N W) (y : N U) :
    (parallel D E n).insert k i (N.product x y) =
      N.product ((D.operation n).insert k i x) (E.pass (max n Y.card) y) +
      N.product (D.pass (max n X.card) x) ((E.operation n).insert k i y) := by
  have hx : k < max n X.card := hk.trans_le (le_max_left ..)
  have hy : k < max n Y.card := hk.trans_le (le_max_left ..)
  simp only [parallel,dite_eq_left hk,operation,dite_eq_left hx,dite_eq_left hy,
    _root_.add_apply,tensor_product,idle_apply]

end Union
end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
