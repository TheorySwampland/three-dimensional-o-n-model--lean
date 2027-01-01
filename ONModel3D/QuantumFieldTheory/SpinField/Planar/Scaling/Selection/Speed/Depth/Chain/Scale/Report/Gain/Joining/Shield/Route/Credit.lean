module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Route.Split

/-! Bound all position-dependent labels at once, even when each
label uses a different analytic kernel of the same budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Acceleration.Start.Transfer
open Acceleration.Start.Local (region budget)
open Network.Volume (Space)
open scoped NNReal

variable {κ I Z : Type} {F : Frame κ} {T : Tuning κ} {X : Finset Site}
    {u r b K t : ℝ} {a θ η : Wide} {s : ℝ≥0} {w : Flow.Family}

open Precision.Seed (Bare)

structure Input (F : Frame κ) (T : Tuning κ) (u r b : ℝ) (η : Wide)
    (K : ℝ) (s : ℝ≥0) (t : ℝ) where
  arc : ℝ → Kernel
  law : ∀ y, Bulk.Law F T u r b η (arc y)
  expansion : Bulk.Expansion arc K s t

variable (G : Decision I)
    (E : I → Input F T u r b η K s t)
    (hb : Bulk.Size F u r b) (hs : 0 < s) (hw : η.val < θ.val) (hK : 1 ≤ K)

def issue (S : Finset I) (i : I) : Bare F u r X η θ (Bulk.rate F T b r K) :=
  Bulk.bare hb (G.measurable S (some i)) (E i).expansion hs (E i).law hw hK X

theorem natural (S : Finset I) (i : I) :
    (issue (X := X) G E hb hs hw hK S i).Natural :=
  Bulk.natural hb (G.measurable S (some i)) (E i).expansion hs (E i).law hw hK X

theorem credit (a : Wide) (j : ℕ) (S R : Finset I) (w : Fiber F u r X) :
    ∑ i ∈ R, ‖(issue G E hb hs hw hK S i).run a j w‖ ≤
      budget F X w.val * Bulk.rate F T b r K ^ (j+1) := by
  let d := Shell.adjust η a
  have hh (i : I) :
      ‖(issue G E hb hs hw hK S i).run a j w‖ ≤
        K^(j+1) * ∫ y in region r X, |Bulk.weight F T b d (G.cell S (some i)) w.val y| := by
    have hn := (Bulk.law_coeff (E i).expansion hs (E i).law j).normal
    exact (Bulk.channel hn T b d w).push.le_of_opNorm_le_of_le
      ((Bulk.channel hn T b d w).bound.trans ((E i).expansion.bound j))
      (N.norm_integralForm_le (Bulk.integrable hb T d (G.measurable S (some i)) w.val X))
  have hp : 0 ≤ K := zero_le_one.trans hK
  refine (sum_le_sum fun i _ => hh i).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (G.total hb T d S R w.val X) (pow_nonneg hp _)).trans ?_
  rw [mul_left_comm,Bulk.rate,mul_pow,mul_comm (K^(j+1))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) ?_
  · exact (le_max_right ..).trans (le_self_pow₀ (le_max_left ..) (Nat.succ_ne_zero _))
  exact add_nonneg (Nat.cast_nonneg _) (Acceleration.Start.cost_nonneg ..)

end Activation.Route

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
