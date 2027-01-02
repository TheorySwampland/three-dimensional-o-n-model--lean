module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Slice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In a box the operator norm of the pullback from the full table is at most a fixed price per site, uniformly over all graph orders and intermediate widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow MeasureTheory
open Network.Volume (Space ball_volume unitVolume unitVolume_pos)
open Acceleration.Support (Carrier Fiber)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open QFTInfra.Foundation (Point radius)
open scoped Classical Topology ENNReal

variable {κ : Type} {F : Frame κ} {u r : ℝ} {m : ℕ}
    (hf : 1 ≤ F.protect) (hu : u ≤ 1)

open Real (exp)
open Acceleration.Start (cost_nonneg)
open Scaling.Selection.Letter.Period.Magnetic (N)

def siteGap (F : Frame κ) (r : ℝ) :=
  gapRate F.ratio.val * ((4*(1+|r|))^3 * unitVolume)

def siteRate (F : Frame κ) (r : ℝ) (η : Wide) := exp (η.val * siteGap F r)

theorem siteRate_one (F : Frame κ) (r : ℝ) (η : Wide) : 1 ≤ siteRate F r η := by
  have hp := gapRate_pos F.ratio.val
  have hv := unitVolume_pos
  unfold siteRate siteGap
  exact Real.one_le_exp_iff.mpr (mul_nonneg η.nonneg (by positivity))

include hf hu in
theorem box_expense (w : Fiber F u r (box m)) :
    expense F.ratio.val w.val.2 ≤ Slot.size F w.val + (box m).card * siteGap F r := by
  have hv (i : Fin w.val.1) : 2 * ‖(w.val.2 i).center‖ ≤ coverRadius r m := by
    unfold coverRadius
    linarith only [in_ball hf hu w i,abs_nonneg r,Nat.cast_nonneg (α := ℝ) m,
      mul_nonneg (abs_nonneg r) (Nat.cast_nonneg m)]
  have hg : gaps w.val.2 (breadth F.ratio.val w.val.2) ≤
      gaps w.val.2 2 + (coverRadius r m)^3 * unitVolume :=
    (omega_mono (fun i => (w.val.2 i).first_pos) (box_breadth hf hu w)).trans
      (upper_ball (fun i => (w.val.2 i).first_pos) (radius_two ..) hv)
  have h := mul_le_mul_of_nonneg_left hg (gapRate_pos F.ratio.val).le
  rw [expense,Slot.size,Fintype.card_fin,siteGap,box_card]
  unfold coverRadius at h
  push_cast
  linarith only [h]

include hf hu in
theorem box_factor (η a : Wide) (w : Fiber F u r (box m)) :
    |Arc.factor η a w| ≤ siteRate F r η ^ (box m).card := by
  rw [siteRate,← Real.exp_natCast_mul,Arc.factor,
    abs_of_pos (div_pos (F.diagram.level_pos ..) (Slot.price_pos ..)),
    div_le_iff₀ (Slot.price_pos ..)]
  change F.diagram.amp w.val * exp (η.val * expense F.ratio.val w.val.2) ≤
    _ * (F.diagram.amp w.val * exp (max η.val a.val * Slot.size F w.val))
  rw [mul_left_comm,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (F.diagram.pos _).le
  refine (mul_le_mul_of_nonneg_left (box_expense hf hu w) η.nonneg).trans ?_
  rw [mul_add,add_comm,mul_left_comm η.val ((box m).card:ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left ..) (cost_nonneg ..))

theorem box_lift (η a : Wide) (z : Table.Map Flow.Family) :
    ‖lift hf hu r (box m) η a z‖ ≤ siteRate F r η ^ (box m).card * ‖z‖ := by
  have hy := zero_le_one.trans (siteRate_one F r η)
  refine (Table.norm_le (mul_nonneg (pow_nonneg hy _) (norm_nonneg _))).mpr fun w => ?_
  rw [lift,ContinuousLinearMap.comp_apply,N.pre_apply,Arc.change,N.pull_apply,norm_mul]
  exact mul_le_mul (box_factor hf hu η a w.2) (Table.norm_eval_le z _)
    (norm_nonneg _) (pow_nonneg hy _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
