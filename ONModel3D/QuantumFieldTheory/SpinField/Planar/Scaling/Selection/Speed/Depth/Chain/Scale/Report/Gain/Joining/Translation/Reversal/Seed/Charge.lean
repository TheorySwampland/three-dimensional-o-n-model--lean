module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Grade

/-! Estimate each derivative using the larger of the observation and domain sizes, without charging the domain diameter at every order. -/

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

open Precision.Shuffle (advance follows splitAt coefficient sign)
variable (x : ℕ → N W) (t : ℝ)

open Acceleration.Start (Operation factor factor_one)

def reverseCost (_D : Record F W η θ B X) := factor B (θ.val-η.val)

theorem reverseCost_one : 1 ≤ D.reverseCost := factor_one D.one (sub_pos.mpr D.room)

theorem schedule (n : ℕ) :
    (D.operation n).Expense (max n X.card) D.reverseCost where
  one := D.reverseCost_one
  relax _ _ := D.pass_bound _
  insert k hk i := by
    simp only [operation,dite_eq_left hk]
    exact (D.channel (le_max_right ..) hk i).bound

theorem history_jet (n l k j : ℕ) :
    D.history x n l k j =
      (D.operation n).jet (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => ℝ)
        (x l)) k j 0 := by
  induction k generalizing j with
  | zero =>
    simp only [history,Operation.jet]
    split <;> rfl
  | succ k ih =>
    simp only [history,advance,splitAt,Operation.jet_successor,ih]

theorem history_bound (h : k+j ≤ n) (l : ℕ) :
    ‖D.history x n l k j‖ ≤ (4*D.reverseCost*(max n X.card:ℕ))^k * ‖x l‖ *
      (2*D.reverseCost)^j := by
  let P : ℝ [×0]→L[ℝ] N W := ContinuousMultilinearMap.constOfIsEmpty ℝ _ (x l)
  rw [D.history_jet]
  have hc := Operation.jet_bound (D.schedule n) P (h.trans (le_max_left ..))
  have hv := ((D.operation n).jet P k j).le_opNorm 0
  rw [Fintype.prod_empty,mul_one] at hv
  simpa only [P,ContinuousMultilinearMap.norm_constOfIsEmpty] using hv.trans hc

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
