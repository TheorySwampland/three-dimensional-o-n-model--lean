module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Local.Packet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge one compensated adjacent change with a single factor of
the small dose, including the counterterm in the original source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant

open Real Set Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_zero expense)
open Equator.Quiet.Profile.Insertion.Frame (transferCost)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {F : Frame} {B d r u v w b M C a q l σ K H E x : ℝ} {z : Site}
    {f g ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν} {Y : Hole}

namespace Dose

theorem step (h : Dose F z f g B r d) (p : F.Transition T u v C a q x)
    (hp : F.Ready P u) (hw : T.margin*u ≤ w) (hs : 8*w ≤ 1) (hr : 4*w ≤ r)
    (hk : Edge K) (hK : 0 < K) (he : F.Oscillation z u g E) (ω : Point 2 → ℝ) :
    Paid (F.region z w) (F.site f) (F.insert u z f ω - F.insert v z f ω)
      (d * F.shortCost P T C a q u x w K E) := by
  let m := T.margin*u
  have hv : v ≤ m := p.adjacent.2.trans (T.margin_mul hp.positive.le)
  have hu : 0 < m := hp.positive.trans_le (p.adjacent.1.trans hv)
  have hm : 8*m ≤ 1 := (mul_le_mul_of_nonneg_left hw (by norm_num)).trans hs
  have hx : 4*m ≤ r := (mul_le_mul_of_nonneg_left hw (by norm_num)).trans hr
  have ha := h.adjacent p hp hm hx
  have hb := (h.transfer p hp hw hs hk hK he).smul d
  have hc := (hp.extend (p.adjacent.1.trans hv) hm).paid_bare h.source z
  have hl : |f (F.position z) * (F.count u - F.count v)| ≤
      d*(B * (T.trace C * a * u^(-q) + T.noise C * exp (-x))) := by
    rw [h.center (by linarith only [hu,hx]),mul_assoc,abs_mul,abs_of_pos h.size.1]
    refine mul_le_mul_of_nonneg_left ?_ h.size.1.le
    rw [abs_mul,abs_of_nonneg (h.trial.range _).1]
    exact mul_le_mul (h.trial.range _).2 p.difference (abs_nonneg _)
      ((h.trial.range 0).1.trans (h.trial.range 0).2)
  have hd := (hc.smul _).mono (mul_le_mul_of_nonneg_right hl hc.nonneg)
  have hi := F.region_mono z hw
  rw [p.mask_cancel hp h.source z m ω,h.shift_packet p hp hx,Frame.mask_smul]
  rw [abs_of_pos h.size.1] at hb
  exact (((ha.extend hi).add hb).sub (hd.extend hi)).mono
    (le_of_eq (by unfold Frame.shortCost m; ring))

end Dose

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant
end
