module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Credit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Credit

/-! A restricted marked issue only has to transport the physical interval of prices. Integrating the selected cells uses the smaller cardinality and the original symbol budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band.Trace

open Finset Network Network.Flow MeasureTheory
open Shield.Frontier.Letter.Activation.Route.Trace (measured cost_crop)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Precision.Seed (Bare)
open Acceleration.Start.Local (budget region)
open Acceleration.Start.Transfer
open scoped Classical NNReal
variable {κ I : Type} {F : Frame κ} {T : Tuning κ} {u r K b t : ℝ}
    {X Y : Finset Site} {η θ : Wide} {s : ℝ≥0}
    (G : Decision I)
    (A : I → Band.Input F T u r b η θ K s t)
    (hb : Bulk.Size F u r b) (hs : 0 < s) (hw : η.val < θ.val) (hK : 1 ≤ K)

def selected (Y : Finset Site) (S : Finset I) (i : I) :
    Bare F u r X η θ (Bulk.rate F T b r K) :=
  Band.bare hb (measured r Y (G.measurable S (some i))) (A i).expansion hs (A i).law hw hK X

theorem credit (hYX : Y ⊆ X) (a : Wide) (j : ℕ) (S R : Finset I) (w : Fiber F u r X) :
    ∑ i ∈ R, ‖(selected G A hb hs hw hK Y S i).run a j w‖ ≤
      budget F Y w.val * Bulk.rate F T b r K ^ (j+1) := by
  let d := Shell.adjust η a
  have hh (i : I) :
      ‖(selected G A hb hs hw hK Y S i).run a j w‖ ≤
        K^(j+1) * ∫ y in region r Y, |Bulk.weight F T b d (G.cell S (some i)) w.val y| := by
    have hn := (Band.law_coeff (A i).expansion hs (A i).law j).normal
    rw [← cost_crop hYX]
    exact (Bulk.channel hn T b d w).push.le_of_opNorm_le_of_le
      ((Bulk.channel hn T b d w).bound.trans ((A i).expansion.bound j))
      (N.norm_integralForm_le (Bulk.integrable hb T d (measured r Y (G.measurable S (some i))) w.val X))
  have hp : 0 ≤ K := zero_le_one.trans hK
  refine (sum_le_sum fun i _ => hh i).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (G.total hb T d S R w.val Y) (pow_nonneg hp _)).trans ?_
  rw [mul_left_comm,Bulk.rate,mul_pow,mul_comm (K^(j+1))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) ?_
  · exact (le_max_right ..).trans (le_self_pow₀ (le_max_left ..) (Nat.succ_ne_zero _))
  exact add_nonneg (Nat.cast_nonneg _) (Acceleration.Start.cost_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band.Trace
end
