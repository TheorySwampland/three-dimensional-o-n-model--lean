module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Trade

/-! Changing the common schedule commutes with relaxation and each coefficient of the insertion operator. -/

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

theorem lower_relax (hm : m ≤ n) (hk : k < m) (x : N W) :
    D.lower (D.level_le hm hk) ((D.operation n).relax k x) =
      (D.operation m).relax k (D.lower (D.level_le hm hk.le) x) := by
  apply N.ext
  intro f
  let L := fun y => N.eval W (D.lower (D.level_le hm hk) ((D.operation n).relax k y)) f
  let J := fun y => N.eval W ((D.operation m).relax k (D.lower (D.level_le hm hk.le) y)) f
  have hL : Tested L := by
    simp only [L,operation,lower,pass,N.eval_push]
    exact ⟨_,fun _ => rfl⟩
  have hJ : Tested J := by
    simp only [J,operation,lower,pass,N.eval_push]
    exact ⟨_,fun _ => rfl⟩
  refine congrFun (D.tested_point (a := D.level n k) hL hJ fun w => ?_) x
  unfold L J
  rw [D.relax_atom (hk.trans_le hm),D.lower_atom,D.lower_atom,D.relax_atom hk]

theorem lower_insert (hd : D.closed) (hm : m ≤ n) (hk : k < m) (i : ℕ) (x : N W) :
    D.lower (D.level_le hm hk) ((D.operation n).insert k i x) =
      (D.operation m).insert k i (D.lower (D.level_le hm hk.le) x) := by
  have h₁ : k < max n X.card := by omega
  have h₂ : k < max m X.card := by omega
  apply N.ext
  intro f
  let L := fun y => N.eval W (D.lower (D.level_le hm hk) ((D.operation n).insert k i y)) f
  let J := fun y => N.eval W ((D.operation m).insert k i (D.lower (D.level_le hm hk.le) y)) f
  have hL : Tested L := by
    simp only [L,operation,dite_eq_left h₁,lower,N.eval_push,Channel.push_eval]
    exact ⟨_,fun _ => rfl⟩
  have hJ : Tested J := by
    simp only [J,operation,dite_eq_left h₂,lower,Channel.push_eval,N.eval_push]
    exact ⟨_,fun _ => rfl⟩
  refine congrFun (D.tested_point (a := D.level n k) hL hJ fun w => ?_) x
  unfold L J
  rw [D.insert_atom (hk.trans_le hm),D.lower_atom,D.insert_atom hk]
  exact congrArg (fun μ => N.eval W μ f)
    (D.lower_run hd (width_lower ..) _ (width_upper ..) i w)

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
