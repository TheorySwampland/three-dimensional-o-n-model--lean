module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Sandwich
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Horizontal
import Mathlib.Tactic.Linarith

/-! Both orientations use the same growing tray. The three successive
differences of its mean conditional entropies telescope for each one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move

open MeasureTheory Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump
open Arm.Slot (charge charge_eq)

variable {S : Finset Sweep.Site → ℝ} {M r d w q t H W : ℝ} {E : Set ℂ}

theorem one_pose (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hside : Side S M) (p : Scale r d w q t H) (he : Sweep.Window E) (h : Near r d q t E) :
    gain S E (tray ((1-d)*r) ((1-d)*r) t H) - gain S E (tray (4*r) (4*r) t (H+5*r)) ≤
      2*tip S M r d q + shift S r d q (2*((1-d)*r)) t (H-t*((1-d)*r)) +
        shift S r d q (4*r+(1-d)*r) (-t) (H+t*((1-d)*r)) +
        (base S r t (H+16*q/d*((1-d)*r)) - base S r t (H-16*q/d*((1-d)*r))) := by
  linarith only [left_bound hs.translate hside p he h,
    right_bound hs.translate hf hside p he h,lower hs.submod hs.translate p he h]

theorem le (hs : StripEntropy S M) (he : ExteriorMonotone S) (hf : Inner.FlipInvariant S)
    (hside : Side S M) (p : Scale r d w q t H) (hw : w ≤ W) (hW : W ≤ 2*r) :
    G S r w (q*r) - G S (2*r) W (q*r) ≤
      4*min (G S (d/8*r) (d/8*r/8) (2*q^2*r)) (32 * |M| * q^4*r^2) +
      (2*flank S r q (2*((1-d)*r)) (t+16*q/d) (H-t*((1-d)*r)) -
        2*flank S r q (2*((1-d)*r)) (t-16*q/d) (H-t*((1-d)*r))) +
      (2*flank S r q (4*r+(1-d)*r) (-t+16*q/d) (H+t*((1-d)*r)) -
        2*flank S r q (4*r+(1-d)*r) (-t-16*q/d) (H+t*((1-d)*r))) +
      (2*base S r t (H+16*q/d*((1-d)*r)) - 2*base S r t (H-16*q/d*((1-d)*r))) := by
  have ha := one_pose hs hf hside p (window_above ..) p.near_above
  have hb := one_pose hs hf hside p (window_below ..) p.near_below
  unfold tip shift at ha hb
  refine (bracket hs.submod he hs.translate p hw hW (window_tray ..) (window_tray ..)).trans ?_
  unfold both
  linarith only [ha,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move
end
