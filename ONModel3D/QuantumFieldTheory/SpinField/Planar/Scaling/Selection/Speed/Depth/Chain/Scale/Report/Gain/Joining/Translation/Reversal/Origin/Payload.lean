module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Plain

/-! At every interior width the generated coefficient sequence ignores the visited set when the input table does. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)


variable {a b : Wide} {t : ℝ}
open Joining.Translation.Reversal.Origin (onChart)
set_option maxHeartbeats 1100000

theorem plain_coeff (hd : D.Natural) (h₁ : η.val < b.val) (h₂ : b.val < θ.val)
    (f : Table.Map (Fiber F u r X)) (k : ℕ) :
    (marked D).finite (N.pre Prod.snd measurable_snd f) b k =
      N.pre Prod.snd measurable_snd ((plain D).finite f b k) := by
  let F₀ := N.pre (fun w : Mark F u r X => w.2) measurable_snd f
  have hm := (finite_equation (marked_closed D hd) F₀ h₁ h₂).2
  have hp := (finite_equation (plain_closed D hd) f h₁ h₂).2
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    refine Table.ext fun w => ?_
    rw [N.pre_apply]
    cases k with
    | zero =>
      simp only [finite,evolution,jet]
      change (marked D).seed F₀ b w = (plain D).seed f b w.2
      apply mul_left_cancel₀ (Slot.price_pos F b.val ((marked D).graph w)).ne'
      rw [(marked D).seed_price _ _ h₁.le]
      change Slot.price F η.val ((plain D).graph w.2) * F₀ w =
        Slot.price F b.val ((plain D).graph w.2) * (plain D).seed f b w.2
      rw [(plain D).seed_price _ _ h₁.le]
      exact congrArg (_ * ·) (N.pre_apply ..)
    | succ k =>
      apply mul_left_cancel₀ (show 0 < ((k+1:ℕ):ℝ) from Nat.cast_pos.mpr (Nat.succ_pos k)).ne'
      change ((k+1:ℕ):ℝ) * (marked D).finite F₀ b (k+1) w =
        ((k+1:ℕ):ℝ) * (plain D).finite f b (k+1) w.2
      rw [← hm b le_rfl h₂.le k w,← hp b le_rfl h₂.le k w.2]
      refine sum_congr rfl fun i _ => ?_
      unfold F₀
      rw [ih (k-i) (Nat.lt_succ_of_le (Nat.sub_le ..))]
      exact plain_visit D b i w _

theorem plain_forecast (hd : D.Natural) (f : Table.Map (Fiber F u r X))
    (ha : η.val < a.val) (hm : a.val < b.val) (hb : b.val < θ.val)
    (hs : Real.exp (2 * charge B 1 a b * |t|) ≤ 3/2) :
    forecast ((marked D).finite (N.pre Prod.snd measurable_snd f)) b t =
      N.pre Prod.snd measurable_snd (forecast ((plain D).finite f) b t) := by
  have h := (finite_summable (plain_closed D hd) f ha hm hb hs).of_norm.hasSum
  let L : Table.Map (Fiber F u r X) →L[ℝ] Table.Map (Mark F u r X) :=
    N.pre Prod.snd measurable_snd
  have hx : HasSum (fun n => t^n • (marked D).finite (N.pre Prod.snd measurable_snd f) b n)
      (L (forecast ((plain D).finite f) b t)) := by
    refine (h.mapL L).congr_fun fun n => ?_
    unfold L
    rw [map_smul,plain_coeff D hd (ha.trans hm) hb]
  exact hx.tsum_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
