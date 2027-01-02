module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Margin

/-! The repriced physical insertion commutes with the change of endpoint at each derivative order. -/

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

theorem margin_insert (hd : D.closed) (hk : k < n) (i : ℕ) (x : N W) :
    D.lower (D.level_margin ha hb n (k+1)) (((E).operation n).insert k i x) =
      (D.operation n).insert k i (D.lower (D.level_margin ha hb n k) x) := by
  have hl : k < max n X.card := hk.trans_le (le_max_left ..)
  apply N.ext
  intro f
  let L := fun y => N.eval W (D.lower (D.level_margin ha hb n (k+1))
    (((E).operation n).insert k i y)) f
  let J := fun y => N.eval W ((D.operation n).insert k i
    (D.lower (D.level_margin ha hb n k) y)) f
  have hL : Tested L := by
    simp only [L,operation,dite_eq_left hl,lower,N.eval_push,Channel.push_eval]
    exact ⟨_,fun _ => rfl⟩
  have hJ : Tested J := by
    simp only [J,operation,dite_eq_left hl,lower,Channel.push_eval,N.eval_push]
    exact ⟨_,fun _ => rfl⟩
  refine congrFun ((E).tested_point (a := (E).level n k) hL hJ fun w => ?_) x
  unfold L J
  rw [(E).insert_atom hk]
  have he (a : Wide) : (E).atom a w = D.atom a w := rfl
  rw [he,D.lower_atom,D.insert_atom hk]
  exact congrArg (fun μ => N.eval W μ f)
    (D.lower_run hd (width_lower ..) (D.level_margin ha hb n (k+1))
      (width_upper ..) i w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
