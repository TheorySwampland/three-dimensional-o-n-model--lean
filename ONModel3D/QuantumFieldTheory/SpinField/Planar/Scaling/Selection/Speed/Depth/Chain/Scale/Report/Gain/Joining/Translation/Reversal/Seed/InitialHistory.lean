module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.InitialInsert

/-! Starting with the same source at a lower price keeps every derivative history and its terminal graph. -/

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
open Precision.Shuffle (advance splitAt)
variable (x y : ℕ → N W) (hd : D.closed)
    (hx : ∀ i, D.lower hθ (x i) = y i)
include hd hg hr hx

theorem lower_history (hk : k ≤ n) (l j : ℕ) :
    D.lower (D.lower_level E hθ hk) (D.history x n l k j) =
      E.history y n l k j := by
  induction k generalizing j with
  | zero =>
    have h : D.lower hθ (D.history x n l 0 j) = E.history y n l 0 j := by
      simp only [history]
      split
      · exact hx _
      exact map_zero _
    convert h using 2
    simp only [level,width_zero]
  | succ k ih =>
    rw [history,history,Precision.Shuffle.advance,Precision.Shuffle.advance]
    simp only [Precision.Shuffle.splitAt,map_add,map_smul,map_sum]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => ?_)
    · rw [D.price_relax E hθ hg hk,ih (Nat.le_of_succ_le hk)]
    rw [D.price_insert E hθ hg hr hd hk,ih (Nat.le_of_succ_le hk)]

theorem lower_exit (hk : k ≤ n) (l j : ℕ) :
    D.exit n k (D.history x n l k j) = E.exit n k (E.history y n l k j) := by
  rw [← D.lower_history E hθ hg hr x y hd hx hk l j]
  have he (μ : N W) :
      E.exit n k μ = D.lower (show η.val ≤ (E.level n k).val from width_lower ..) μ := by
    apply N.ext
    intro f
    simp only [exit,ContinuousLinearMap.coe_coe,lower,N.eval_push]
    refine congrArg _ (Table.ext fun w => ?_)
    simp only [N.pull_apply,id_eq,hg]
  rw [he,D.lower_trans]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
