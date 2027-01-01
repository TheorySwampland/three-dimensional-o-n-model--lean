module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Shift
import Mathlib.Tactic.Abel
/-! Transport the full marked insertion through an idle component's change of price. -/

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

variable (D)

theorem shift_run (hd : D.closed) (ha : η.val ≤ a.val) (hb : b.val ≤ θ.val)
    (he : b.val - q*D.loss n = a.val) (i : ℕ) (w : W) :
    D.shift n q (Slot.price F b.val (D.graph w) • D.run b i w) =
      Slot.price F a.val (D.graph w) • D.run a i w := by
  have ht : a.val ≤ b.val := he.symm.trans_le
    (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (D.loss_nonneg _)))
  apply N.ext
  intro f
  rw [map_smul,map_smul,_root_.smul_apply,map_smul,_root_.smul_apply,shift,N.eval_push]
  rw [hd a b ha ht hb i w f _ (by
    intro y
    rw [N.pull_apply,← he,sub_sub_cancel,id_eq]),smul_eq_mul,smul_eq_mul,← mul_assoc,price_damp,sub_sub_cancel]

theorem shift_insert (hd : D.closed) (hk : k+q < n) (i : ℕ) (x : N W) :
    D.shift n q ((D.operation n).insert k i x) =
      (D.operation n).insert (k+q) i (D.shift n q x) := by
  have hl : k < n := by omega
  have h₁ : k < max n X.card := by omega
  have h₂ : k+q < max n X.card := by omega
  apply N.ext
  intro f
  let L := fun y => N.eval W (D.shift n q ((D.operation n).insert k i y)) f
  let J := fun y => N.eval W ((D.operation n).insert (k+q) i (D.shift n q y)) f
  have hL : Tested L := by
    simp only [L,operation,dite_eq_left h₁,shift,N.eval_push,Channel.push_eval]
    exact ⟨_,fun _ => rfl⟩
  have hJ : Tested J := by
    simp only [J,operation,dite_eq_left h₂,shift,Channel.push_eval,N.eval_push]
    exact ⟨_,fun _ => rfl⟩
  refine congrFun (D.tested_point (a := D.level n k) hL hJ fun w => ?_) x
  unfold L J
  rw [D.shift_atom hk.le,D.insert_atom hl,D.insert_atom hk]
  apply congrArg (fun μ => N.eval W μ f)
  refine D.shift_run (a := D.level n (k+q+1)) (b := D.level n (k+1)) hd (width_lower ..) (width_upper ..) ?_ _ _
  rw [level,level,Acceleration.Start.width_val D.room (by omega : 0 < max n X.card) (show k+1 ≤ max n X.card from h₁),
    Acceleration.Start.width_val D.room (by omega : 0 < max n X.card) (show k+q+1 ≤ max n X.card from h₂),Nat.add_right_comm k q 1,
    Nat.cast_add (k+1) q,add_mul,loss]
  abel

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
