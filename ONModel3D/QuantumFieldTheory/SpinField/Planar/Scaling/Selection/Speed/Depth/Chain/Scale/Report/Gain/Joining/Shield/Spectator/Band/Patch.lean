module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Credit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Route.Priced

/-! Keep the original number of letter choices and use the same compatibility relation on the exact width interval of activation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow MeasureTheory Finset
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Acceleration.Start.Transfer
open Acceleration.Start.Local (region budget)
open Network.Volume (Space)
open scoped NNReal Classical

variable {κ I Z : Type} {F : Frame κ} {T : Tuning κ} {X : Finset Site}
    {u r b K t : ℝ} {a θ η : Wide} {s : ℝ≥0} {w : Flow.Family}

open Precision.Seed (Bare)

variable [Fintype I] [DecidableEq I] [Fintype Z]
    (G : Decision I)
    (E : Z → I → Input F T u r b η θ K s t)
    (hb : Bulk.Size F u r b) (hs : 0 < s) (hw : η.val < θ.val) (hK : 1 ≤ K)

def patch (X : Finset Site) : Patch I Z F u r X η θ (fee F T b r K Z) where
  run a j S i z w :=
    N.reindex Prod.snd measurable_snd ((issue G (E z) hb hs hw hK S i).run a j w)
  positive := mul_nonneg (zero_le_one.trans (le_max_left ..))
    (zero_le_one.trans (Bulk.rate_one F T b r hK))
  measured a j S i z f := by
    simp only [N.eval_reindex]
    exact (issue G (E z) hb hs hw hK S i).test _ _ _
  bound a _ _ j S w := by
    rw [sum_comm]
    refine le_trans (b := ∑ _z : Z, budget F X w.val * Bulk.rate F T b r K ^ (j+1))
      (sum_le_sum fun z _ => ?_) ?_
    · exact le_trans (sum_le_sum fun i _ => N.reindex_bound _ _ _)
        (credit G (E z) hb hs hw hK a j S Sᶜ w)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm,fee,mul_pow]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
      (pow_nonneg (zero_le_one.trans (Bulk.rate_one F T b r hK)) _)) ?_
    · exact (le_max_right ..).trans (le_self_pow₀ (le_max_left ..) (Nat.succ_ne_zero _))
    exact add_nonneg (Nat.cast_nonneg _) (Acceleration.Start.cost_nonneg ..)

theorem patch_eval (ha : η.val ≤ a.val) (j : ℕ) (S : Finset I) (i : I) (z : Z)
    (w : Fiber F u r X) (f : Table.Map (Fiber F u r X)) :
    N.eval _ ((patch G E hb hs hw hK X).run a j S i z w) f =
      ∫ y in region r X, Bulk.weight F T b a (G.cell S (some i)) w.val y *
        Bulk.placed ((E z i).expansion.z j) F T b a (N.pre Prod.snd measurable_snd f) w.val y := by
  simp only [patch,N.eval_reindex]
  exact Band.kernel_eval hb (G.measurable _ _) (E z i).expansion hs (E z i).law hw hK ha j w _

theorem priced (X : Finset Site) : (patch G E hb hs hw hK X).Priced := by
  intro a d ha had hd j S i z w f g he
  let D := fun R => issue (X := X) G (E z) hb hs hw hK R i
  have hh := Patch.compatible D (fun R => natural G (E z) hb hs hw hK R i)
    a d ha had hd j S w (N.pre Prod.snd measurable_snd f) (N.pre Prod.snd measurable_snd g)
  simp only [patch,N.eval_reindex]
  exact hh fun y => by rw [N.pre_apply,N.pre_apply]; exact he y.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
