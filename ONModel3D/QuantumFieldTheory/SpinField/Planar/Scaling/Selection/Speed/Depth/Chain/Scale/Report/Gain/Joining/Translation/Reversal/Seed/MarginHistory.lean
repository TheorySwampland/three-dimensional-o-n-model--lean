module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.MarginStep

/-! Lowering along the two endpoint schedules commutes with the complete unprojected derivative history. -/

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

theorem margin_history (hk : k ≤ n) (l j : ℕ) :
    D.lower (D.level_margin ha hb n k) ((E).history x n l k j) =
      D.history x n l k j := by
  induction k generalizing j with
  | zero =>
    have h := D.lower_same θ (D.history x n l 0 j)
    simp only [history] at h ⊢
    have he (d : Wide) (hd' : d.val < θ.val) :
        Acceleration.Start.width hd' (max n X.card) 0 = θ := width_zero ..
    convert h using 2
    simp only [level,he]
  | succ k ih =>
    rw [history,history,Precision.Shuffle.advance,Precision.Shuffle.advance]
    simp only [Precision.Shuffle.splitAt,map_add,map_smul,map_sum]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => ?_)
    · rw [D.margin_pass ha hb hk,ih (Nat.le_of_succ_le hk)]
    rw [D.margin_insert ha hb hd hk,ih (Nat.le_of_succ_le hk)]

theorem margin_exit (hk : k ≤ n) (l j : ℕ) :
    D.lower ha.le ((E).exit n k ((E).history x n l k j)) =
      D.exit n k (D.history x n l k j) := by
  rw [← D.margin_history ha hb x hd hk l j]
  change D.lower ha.le (D.lower (show b.val ≤ ((E).level n k).val from width_lower ..) _) =
    D.lower (show η.val ≤ (D.level n k).val from width_lower ..)
      (D.lower (D.level_margin ha hb n k) _)
  rw [D.lower_trans,D.lower_trans]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
