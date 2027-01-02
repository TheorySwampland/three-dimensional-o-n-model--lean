module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.InitialPrice

/-! A physical insertion evaluated below the common cutoff can be transferred through the actual discount, including its full response on arbitrary testing measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow MeasureTheory
open scoped Classical
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel width_lower width_upper width_zero)
variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ χ : Wide} {B C : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η χ B X) (E : Record F W η θ C X)
    (hθ : θ.val ≤ χ.val) (hg : E.graph = D.graph)
    (hr : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → E.run a = D.run a)
set_option maxHeartbeats 800000

include hg hr in
theorem price_insert (hd : D.closed) (hk : k < n) (i : ℕ) (x : N W) :
    D.lower (D.lower_level E hθ (show k+1 ≤ n from hk)) ((D.operation n).insert k i x) =
      (E.operation n).insert k i (D.lower (D.lower_level E hθ hk.le) x) := by
  have hl : k < max n X.card := hk.trans_le (le_max_left ..)
  apply N.ext
  intro f
  let L := fun y => N.eval W (D.lower (D.lower_level E hθ (show k+1 ≤ n from hk))
    ((D.operation n).insert k i y)) f
  let J := fun y => N.eval W ((E.operation n).insert k i
    (D.lower (D.lower_level E hθ hk.le) y)) f
  have hL : Tested L := by
    simp only [L,operation,dite_eq_left hl,lower,N.eval_push,Channel.push_eval]
    exact ⟨_,fun _ => rfl⟩
  have hJ : Tested J := by
    simp only [J,operation,dite_eq_left hl,lower,Channel.push_eval,N.eval_push]
    exact ⟨_,fun _ => rfl⟩
  refine congrFun (D.tested_point (a := D.level n k) hL hJ fun w => ?_) x
  unfold L J
  rw [D.insert_atom hk,D.lower_atom,← D.atom_price E hg,E.insert_atom hk,hg,
    hr (E.level n (k+1)) (width_lower ..) (width_upper ..)]
  exact congrArg (fun μ => N.eval W μ f)
    (D.lower_run hd (width_lower ..) (D.lower_level E hθ (show k+1 ≤ n from hk))
      (width_upper ..) i w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
