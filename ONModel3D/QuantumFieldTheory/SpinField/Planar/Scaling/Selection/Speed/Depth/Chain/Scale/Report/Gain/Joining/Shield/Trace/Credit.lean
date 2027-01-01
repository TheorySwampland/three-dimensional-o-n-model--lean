module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Bulk

/-! Charge the clipped labelled kernels once per bulk position. The aggregate bound depends on the alphabet alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route.Trace

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Precision.Seed (Bare Mark)

variable {κ I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {u r B C K : ℝ} {X Y : Finset Site} {η θ a d : Wide}
open Acceleration.Start.Local (Row budget budget_nonneg region site)
open Acceleration.Start.Contact (PointRow length_le)
open Acceleration.Start.Transfer
open scoped NNReal
open Network.Volume (Space)

variable {T : Tuning κ} {b t : ℝ} {E : Set (Flow.Family × Space)}
    {x : ℝ → Kernel} {s : ℝ≥0}
variable (G : Decision I)
    (A : I → Input F T u r b η K s t)
    (hb : Bulk.Size F u r b) (hs : 0 < s) (hw : η.val < θ.val) (hK : 1 ≤ K)

def selected (Y : Finset Site) (S : Finset I) (i : I) :
    Bare F u r X η θ (Bulk.rate F T b r K) :=
  Bulk.bare hb (measured r Y (G.measurable S (some i))) (A i).expansion hs (A i).law hw hK X

omit [Fintype I] [DecidableEq I] in
theorem credit (hYX : Y ⊆ X) (a : Wide) (j : ℕ) (S R : Finset I) (w : Fiber F u r X) :
    ∑ i ∈ R, ‖(selected G A hb hs hw hK Y S i).run a j w‖ ≤
      budget F Y w.val * Bulk.rate F T b r K ^ (j+1) := by
  let d := Shell.adjust η a
  have hh (i : I) :
      ‖(selected G A hb hs hw hK Y S i).run a j w‖ ≤
        K^(j+1) * ∫ y in region r Y, |Bulk.weight F T b d (G.cell S (some i)) w.val y| := by
    have hn := (Bulk.law_coeff (A i).expansion hs (A i).law j).normal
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


theorem collect (hK : 1 ≤ K) (a : Wide) (j : ℕ) (S : Finset I)
    (w : Fiber F u r X) (Y : Finset Site)
    (P : I → Z → Bare F u r X η θ (Bulk.rate F T b r K))
    (hP : ∀ z, ∑ i ∈ Sᶜ, ‖(P i z).run a j w‖ ≤
      budget F Y w.val * Bulk.rate F T b r K ^ (j+1)) :
    ∑ i ∈ Sᶜ, ∑ z, ‖(P i z).run a j w‖ ≤ budget F Y w.val * fee F T b r K Z ^ (j+1) := by
  rw [sum_comm]
  refine le_trans (sum_le_sum (fun z _ => hP z)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm,fee,mul_pow]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
    (pow_nonneg (zero_le_one.trans (Bulk.rate_one F T b r hK)) _)) (budget_nonneg ..)
  exact (le_max_right ..).trans (le_self_pow₀ (le_max_left ..) (Nat.succ_ne_zero _))

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
