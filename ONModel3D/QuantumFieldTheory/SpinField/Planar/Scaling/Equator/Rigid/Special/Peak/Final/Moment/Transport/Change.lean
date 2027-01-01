module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Transport.Band
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Transfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum weak annular increments up to the last wall, for any growth below nine quarters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian Critical
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub mass_pos)
open Frame.Shell (δ)

namespace Transport

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p : Hole} {U R L A Q s : ℝ} {X : Observable}


namespace Local

variable (h : Local F P f l R d L)
include h


theorem change (hw : l ≤ w) (hw' : w ≤ R) (hn : 5 ≤ Count.inner (exp F.t) w)
    (hx : IsBoundedObservable X)
    (hs : DependsOn X (box (Count.inner (exp F.t) w) : Set Site))
    (hp : s ∈ Ico (0:ℝ) (9/4)) (hq : 0 ≤ Q)
    (hP : ∀ u ∈ Icc w R, prediction X (Count.inner (exp F.t) u) ≤ Q*(R/u)^s) :
    Paid (F.region 0 R) (F.site f) (F.mask w 0 f X - F.mask R 0 f X)
      (transferCost P.A (allowance P d R L) s * Q * expense R) := by
  have he := h.ready.positive.trans_le hw
  have hr := he.trans_le hw'
  have ha := P.wall.pos
  have hc := h.nonneg
  let J := allowance P d R L
  change 0 ≤ J at hc
  let N := P.A*J*8^(9/4:ℝ)*2^s*Q*R^s
  have hN : 0 ≤ N := by unfold N; positivity
  have eq : N * dyadicCost (9/4-s) * R^(9/4-s) = transferCost P.A J s * Q * expense R := by
    have hv : R^s * R^(9/4-s) = expense R := by
      rw [← rpow_add hr,expense,show s + (9/4-s) = 9/4 by ring]
    rw [← hv]
    unfold N transferCost
    ring
  rw [← show N * dyadicCost (9/4-s) * R^(9/4-s) =
      transferCost P.A (allowance P d R L) s * Q * expense R from eq]
  refine Paid.dyadic he hw' (sub_pos.mpr hp.2) hN (fun t => F.mask t 0 f X) ?_
  intro u v hu huv hv hh
  have hu' := he.trans_le hu
  have hv' := hu'.trans_le huv
  have ht := Frame.term_le hp.1 hr hu' hv' hh
  have hi := inner_mono F.t hu
  have h₁ := h.step (hw.trans hu) huv hv (hn.trans hi) hx (dependsOn_box_mono hi hs)
  refine (h₁.extend (F.region_mono 0 hv)).mono ?_
  calc
    _ ≤ P.A * (Q * (R/u)^s) * (J * expense (8*v)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP _ ⟨hu,huv.trans hv⟩)
        ha.le) (by unfold expense; positivity)
    _ = P.A*Q*J * ((R/u)^s * expense (8*v)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ P.A*Q*J)).trans_eq
      (by unfold N; ring)

theorem move (hw : l ≤ w) (hw' : w ≤ R) (hn : 5 ≤ Count.inner (exp F.t) w)
    (hx : IsBoundedObservable X)
    (hs : DependsOn X (box (Count.inner (exp F.t) w) : Set Site))
    (hp : s ∈ Ico (0:ℝ) (9/4)) (hq : 0 ≤ Q)
    (hP : ∀ u ∈ Icc w R, prediction X (Count.inner (exp F.t) u) ≤ Q*(R/u)^s) :
    |F.mean f (F.mask w 0 f X) - F.mean f (F.mask R 0 f X)| ≤
      transferCost P.A ((P.C+L)*8^(3/4:ℝ)) s * Q * d * R^3 := by
  have ht := h.change hw hw' hn hx hs hp hq hP
  have hρ := h.ready.smooth
  have hm (r : ℝ) : IsBoundedObservable (F.mask r 0 f X) := by
    have hg := h.source.removed F r 0
    exact hx.mul (covered_weight hρ (f := -F.removed r 0 f) ⟨hg.integrable.neg,hg.compact.neg⟩)
  rw [← mean_sub (covered_weight hρ h.source.toCompactSource) (hm w) (hm R)]
  refine (paid_mean P.free hρ h.source.toCompactSource h.source.nonneg ht).trans_eq ?_
  have hr := zero_lt_one.trans_le h.range
  have hv : R^(3/4:ℝ)*R^(9/4:ℝ) = R^3 := by
    rw [← rpow_add hr,show (3:ℝ)/4+9/4 = (3:ℕ) by norm_num,rpow_natCast]
  rw [allowance,expense,mul_rpow (by norm_num) hr.le,← hv]
  unfold transferCost
  ring

end Local
end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
