module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Complex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exponential reserve at a single late layer pays the entire fixed-volume table cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack

open Finset Filter Metric Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet support subset_support)
open Acceleration.Cluster (Scheme site)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (stack)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m : ℕ}
    {X : Finset Site} {T : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H T)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

open Acceleration.Scalar (Hull embed test test_norm test_embed)
open Shield.Frontier.Letter.Activation.Record
open Real (exp)

open Acceleration.Bundle (Activity)
variable {M L D₀ q : ℝ} {n : ℕ} {t : ℂ}
    {y : Hull (Activity F u r)} {v : Hull Tape}

def overhead (F : Frame κ) (r : ℝ) (η : Wide) (X : Finset Site) : ℝ :=
  exp (η.val * Arc.overhead F r X) * exp η.val

theorem output_bound (q : ℝ) (y : Hull (Activity F u r)) (v : Hull Tape) :
    ‖output g η h q y v‖ ≤ overhead F r η (support T) * ‖v‖ *
      ∏ X ∈ T, 2*‖slot F u r (q^2) X y‖ := by
  let x := fun i => slot F u r (q^2) (site h i) y
  refine ((operator g η h x).le_opNorm v).trans ?_
  refine (mul_le_mul_of_nonneg_right (((operator g η h).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (operator_bound g η h)
      (prod_nonneg fun _ _ => norm_nonneg _))) (norm_nonneg _)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,← site_prod h (fun X => ‖slot F u r (q^2) X y‖)]
  unfold x overhead
  ring

theorem pay (he : T ≠ ∅) (hm : overhead F r η (support T) * ‖v‖ ≤ 2^n)
    (hx : ∀ X ∈ T, (2:ℝ)^(n+1+X.card) * ‖slot F u r (q^2) X y‖ ≤ lastCost L D₀ n t X) :
    ‖output g η h q y v‖ ≤ ∏ X ∈ T, lastCost L D₀ n t X := by
  have hh : overhead F r η (support T) * ‖v‖ ≤ ∏ _ ∈ T, (2:ℝ)^n := by
    rw [prod_const]
    exact hm.trans (le_self_pow₀ (one_le_pow₀ one_le_two) ((card_pos.mpr (ne_empty_iff_nonempty.mp he)).ne'))
  refine (output_bound g η h q y v).trans ((mul_le_mul_of_nonneg_right hh
    (prod_nonneg fun _ _ => mul_nonneg zero_le_two (norm_nonneg _))).trans ?_)
  rw [← prod_mul_distrib]
  refine prod_le_prod₀ (fun X _ => by positivity) fun X hX => ?_
  rw [← mul_assoc,← pow_succ]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _)) (norm_nonneg _)).trans (hx X hX)

theorem budget (F : Frame κ) (r : ℝ) (η : Wide) (M : ℝ) (W : Finset Site) :
    ∀ᶠ n : ℕ in atTop, ∀ X ⊆ W, overhead F r η X * M ≤ 2^n := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [(eventually_all_finset W.powerset).mpr
    (fun X _ => ht.eventually_ge_atTop (overhead F r η X * M))] with n hn X hX
  exact hn X (mem_powerset.mpr hX)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack
end
