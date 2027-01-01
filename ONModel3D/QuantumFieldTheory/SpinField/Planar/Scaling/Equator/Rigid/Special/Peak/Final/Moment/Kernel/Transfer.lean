module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transport a projected observable against the smaller truncation. Its total mass is charged at the final cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)
open Source.Tail
open Source.Tail.Center (Window screen extra)
open Gap.Infinity (reduced reduced_bounded reduced_support reduced_invariant reduced_price reduced_mean)

variable {F : Frame} {f : Point 2 → ℝ} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B C D J K M P R p k w : ℝ}
    {n d : ℕ}

structure Setup (F : Frame) (f : Point 2 → ℝ) (A B C D J R p : ℝ) (n d : ℕ) : Prop where
  free : IsFreeBoundaryState betaChi F.ν
  source : PositiveSource f B
  floor : 1 ≤ B
  thin : Band.Thin A f
  unit : 1 ≤ A
  size : A ≤ R/J
  cost : 0 < C
  exponent : p ∈ Ioc 1 (9/8)
  gain : Gain F.ν p C n d
  allow : Band.Allow F.ν B D
  allowance : 1 ≤ D
  setting : Center.Scale F R J d n

def budget (F : Frame) (f : Point 2 → ℝ) (J R : ℝ) := F.mass (F.removed (R/J) 0 f)

theorem budget_nonneg (F : Frame) (f : Point 2 → ℝ) (J R : ℝ) : 0 ≤ budget F f J R :=
  integral_nonneg fun _ => (exp_pos _).le

theorem one_paid (I : Finset Site) (a : Site → ℝ) : Paid I a 1 1 := by
  have hh : IsBoundedObservable (1:Observable) := .of_continuous continuous_const
  exact Paid.direct hh (fun _ _ _ => rfl) (fun Ω _ => Price.mean_abs_le Ω a hh
    (fun _ => abs_one.le))

variable (h : Setup F f A B C D J R p n d)
include h

theorem Setup.mass (hk : 1 ≤ k) (hr : k ≤ R/J) : F.mass (F.removed k 0 f) ≤ budget F f J R := by
  have hf := h.source.removed F k 0
  refine Frame.mass_mono h.free h.setting.smooth.1 hf.toCompactSource
    (h.source.removed F (R/J) 0).toCompactSource hf.nonneg (fun y => ?_)
  exact mul_le_mul_of_nonneg_left (Insertion.cut_mono (zero_lt_one.trans_le hk) hr _) (h.source.nonneg y)

theorem Setup.transfer (hk : 1 ≤ k) (hr : k ≤ R/J)
    (hx : Paid (box (screen F k-1)) (F.site (F.removed k 0 f)) X M) :
    prediction (reduced F.ν (X * F.weight (F.removed k 0 f))) (Count.inner (exp F.t) R) ≤
      C * 20000^p * k^p * R^(-p) * M * budget F f J R := by
  have e : Window F k := ⟨h.setting.length,hk,h.setting.smooth⟩
  have hd := e.compact f
  have hf := h.source.removed F k 0
  have ht := Center.paid_wall h.free e.smooth.1 hf hd (by have h' := e.positive; omega)
    (Finset.Subset.refl _) hx (h.mass hk hr)
  have hz := hx.bounded.mul (Frame.covered_weight e.smooth.1 hf.toCompactSource)
  have hs : DependsOn (X * F.weight (F.removed k 0 f)) (box (screen F k) : Set Site) := by
    have hi := Finset.coe_subset.mpr (Cut.box_subset (Nat.sub_le (screen F k) 1))
    exact fun _ _ g => congrArg₂ (· * ·) (hx.support.mono hi g)
      ((hd.weight_support e.smooth.1 hf.integrable).mono hi g)
  have hh := h.gain _ (h.setting.start hk) _
    ((h.setting.room hk hr).trans (wall_le F R)) _ hz hs
  have hc := h.cost
  have hp := zero_lt_one.trans h.exponent.1
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) h.setting.radius
  have hk' := zero_lt_one.trans_le hk
  have hw : 0 < (Source.Tail.wall F R:ℝ) := lt_of_lt_of_le (by positivity) h.setting.wall_range.1
  have hv := div_le_div_of_nonneg_left (Nat.cast_nonneg (screen F k)) hw
    (Nat.cast_le.mpr (wall_le F R))
  have hy := rpow_le_rpow (by positivity) (hv.trans (h.setting.fraction hk)) hp.le
  refine hh.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hy hc.le)
    ht (prediction_nonneg ..) (by positivity)).trans_eq ?_)
  rw [div_rpow (by positivity) hR.le,mul_rpow (by norm_num) hk'.le,rpow_neg hR.le]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel
end
