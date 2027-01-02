module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.BoxPrice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Change
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pay for changing the argument of a tested polynomial whose coefficients are allowed to grow slowly. The precision need not grow with the truncation order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Filter Asymptotics Finset
open Meet (jet PositiveScale BoundedCoeff window)
open Meet (rate)
open Meet.Green (Controlled Slow rate_small slow_of_bound rate_pos)
open Meet.Trajectory (Growth Position layer)
open Meet.Resolvent (Sequence)
open Selection.Path (bounded_reindex)
open Selection.Path.Series (Family)
open Lag.Recenter (room included pay_radius)
open scoped Topology

variable {X E Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l : Filter ℕ} {w : ℕ → ℝ} {k N : ℕ} {τ : ℕ → ℕ} {x z : ℕ → X}
    {i : ℕ → ℤ} {H : Family ℕ X X}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}

theorem perturb {Q : Family ℕ X ℝ}
    (hw : PositiveScale l w) (hq : Controlled l w Q)
    (hx : Tendsto x l (𝓝 0)) (hz : Tendsto z l (𝓝 0))
    (he : ∀ᶠ s in l, ‖x s - z s‖ ≤ w s^(N+1)) (k : ℕ) :
    (fun s => jet Q k x s - jet Q k z s) =O[l] fun s => w s^N := by
  simp only [Meet.jet_eq_sum,← sum_sub_distrib]
  refine IsBigO.fun_sum (A := fun i s => Meet.term Q i x s - Meet.term Q i z s) fun i _ => ?_
  have hi := slow_cancel hw ((Meet.Taylor.slow_const hw (i:ℝ)).mul (hq i).norm)
  refine IsBigO.of_norm_eventuallyLE ?_
  filter_upwards [hi,he,hw.pos,hx.norm.eventually_le_const (by simp : ‖(0:X)‖ < 1),
    hz.norm.eventually_le_const (by simp : ‖(0:X)‖ < 1)] with s hi he hp hx hz
  refine (Actual.Window.difference (Q s) hx hz i).trans
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
  refine le_trans ?_ (mul_le_of_le_one_left (pow_nonneg hp.le N) hi)
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
