module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Trade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Width

/-! Lower a registered graph measure to the common terminal price. The map preserves the graph and its exact label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

def lower {a b : Wide} (h : a.val ≤ b.val) : N W →L[ℝ] N W :=
  N.push id (fun w => damp F (b.val-a.val) (D.graph w)) measurable_id
    ((Acceleration.Start.measurable_damp _ _).comp D.measured)
    zero_le_one (fun _ => damp_bound _ (sub_nonneg.mpr h) _)

theorem lower_same (a : Wide) (x : N W) : D.lower (le_refl a.val) x = x := by
  apply N.ext
  intro f
  rw [lower,N.eval_push]
  refine congrArg _ (Table.ext fun w => ?_)
  simp only [N.pull_apply,id_eq,sub_self,damp,neg_zero,zero_mul,Real.exp_zero,one_mul]

theorem lower_atom (h : a.val ≤ b.val) (w : W) :
    D.lower h (D.atom b w) = D.atom a w := by
  rw [atom,map_smul,lower,N.push_dirac,smul_smul,price_damp,sub_sub_cancel,id_eq,atom]

theorem lower_trans (h : a.val ≤ b.val) (h' : b.val ≤ c.val) (x : N W) :
    D.lower h (D.lower h' x) = D.lower (h.trans h') x := by
  apply N.ext
  intro f
  simp only [lower,N.eval_push]
  refine congrArg _ (Table.ext fun w => ?_)
  simp only [N.pull_apply,id_eq,← mul_assoc]
  rw [Precision.Seed.Bare.damp_sum _ _ _ _ (sub_add_sub_cancel c.val b.val a.val)]

theorem lower_run (hd : D.closed) (ha : η.val ≤ a.val) (hab : a.val ≤ b.val)
    (hb : b.val ≤ θ.val) (i : ℕ) (w : W) :
    D.lower hab (Slot.price F b.val (D.graph w) • D.run b i w) =
      Slot.price F a.val (D.graph w) • D.run a i w := by
  apply N.ext
  intro f
  rw [map_smul,map_smul,_root_.smul_apply,map_smul,_root_.smul_apply,lower,N.eval_push]
  rw [hd a b ha hab hb i w f _ (by intro y; rw [N.pull_apply,id_eq]),
    smul_eq_mul,smul_eq_mul,← mul_assoc,price_damp,sub_sub_cancel]

theorem level_le (hm : m ≤ n) (hk : k ≤ m) : (D.level m k).val ≤ (D.level n k).val :=
  Precision.Seed.Bare.wide D.room (max_le_max hm le_rfl) (hk.trans (le_max_left ..))

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
