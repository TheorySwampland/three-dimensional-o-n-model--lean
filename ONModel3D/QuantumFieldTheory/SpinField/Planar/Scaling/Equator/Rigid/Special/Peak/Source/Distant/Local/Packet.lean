module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Local.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the normalized field for the packet price, and use the
original positive field for every transfer between guards. -/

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

variable (h : Dose F z f g B r d) (p : F.Transition T u v C a q x)
    (hp : F.Ready P u)
include h p hp

theorem shift_packet (hr : 4*(T.margin*u) ≤ r) :
    shift z (F.packet u v z f) = d • shift z (F.packet u v z g) := by
  have hv := p.adjacent.2.trans (T.margin_mul hp.positive.le)
  have hv' := hp.positive.trans_le p.adjacent.1
  rw [Frame.packet_shift hp.smooth hp.positive p.adjacent p.prepared.room hp.resolution h.source,
    Frame.packet_shift hp.smooth hp.positive p.adjacent p.prepared.room hp.resolution h.trial,
    h.field hp.positive p.adjacent.1 (by linarith only [hr,hv]),
    h.center (by linarith only [hr,hv,hv']),smul_sub,mul_smul_comm,smul_smul,mul_assoc]

theorem transfer (hw : T.margin*u ≤ w) (hs : 8*w ≤ 1)
    (hk : Edge K) (hK : 0 < K) (he : F.Oscillation z u g E) :
    Paid (F.region z w) (F.site f) (F.mask (T.margin*u) z f (shift z (F.packet u v z g)))
      ((P.A + transferCost P.A P.C 1)*T.bandPrice C a q u (w/64) x B (F.loss u B K E)) := by
  have hu := hp.positive
  have hm : u ≤ T.margin*u := by linarith only [T.margin_mul hu.le,hu]
  have hl := hp.segment hm hw hs
  have hB := (h.trial.range 0).1.trans (h.trial.range 0).2
  have hf := Frame.loss_nonneg hp.smooth hu hB hK (he.nonneg hu)
  have ht := T.bandPrice_nonneg (r := q) (x := x) p.cost p.size hu
    (show 0 < w/64 by have := hl.start.trans_le hw; positivity) hB hf
  have hm' := hp.extend hm (by linarith only [hw,hs])
  refine hm'.paid_transfer hw hs h.source (Frame.packet_bounded p.prepared.scalar.bounded u v z g)
    (dependsOn_box_mono (Frame.covers_margin p.prepared.room T)
      (Frame.packet_support p.prepared.inner_scalar v z g)) z
    (p := 1) (by constructor <;> norm_num) ht ?_
  intro y hy
  have hy' := hl.start.trans_le hy.1
  have hw' := hy'.trans_le hy.2
  have h₁ : y/64 ∈ Ioc (0:ℝ) 1 := ⟨by positivity,by linarith only [hs,hy.2]⟩
  have h₂ : 64*(T.E.c:ℝ)*u ≤ y/64 := by
    rw [← T.margin_eq]
    exact div_le_div_of_nonneg_right hy.1 (by norm_num)
  refine (p.packet_price hp.smooth hk hK hp.resolution h.trial he h₁ h₂).trans ?_
  have hh := T.bandPrice_scale (r := q) (x := x) p.cost p.size hu
    (show 0 < w/64 by positivity) hB hf ((one_le_div hy').mpr hy.2)
  rw [show w/64/(w/y) = y/64 by field_simp] at hh
  rwa [rpow_one]

end Dose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant
end
