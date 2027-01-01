module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Joint.Target
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The grid point closest to the source center lies in the required annulus. A cutoff smaller than one millionth of the separation leaves the entire origin neighborhood empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Joint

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
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (siteAt)
variable {c : Point 2} {j : Site} {L : ℝ}

structure Setting (F : Frame) (c : Point 2) (J L : ℝ) : Prop where
  length : 10^6 ≤ exp F.t
  smooth : F.ρ ∈ Ioc (0:ℝ) (1/10^10)
  distance : L = 1 + ‖c‖
  ratio : 10^6 ≤ J
  scale : 10*J ≤ L

namespace Setting

variable (h : Setting F c J L)
include h

theorem large : 10^6 ≤ L := by linarith only [h.ratio,h.scale]

theorem near : dist (F.position (siteAt F c)) c ≤ 1 :=
  (F.position_dist c).trans (exp_le_one_iff.mpr (neg_nonpos.mpr
    (one_le_exp_iff.mp (le_trans (by norm_num) h.length))))

theorem depth : L-2 ≤ ‖F.position (siteAt F c)‖ ∧ ‖F.position (siteAt F c)‖ ≤ L := by
  have h₁ := abs_norm_sub_norm_le (F.position (siteAt F c)) c
  rw [← dist_eq_norm] at h₁
  have hh := abs_le.mp (h₁.trans h.near)
  constructor <;> linarith only [h.distance,hh.1,hh.2]

theorem radius : 10 ≤ L/J ∧ L/J ≤ L/10^6 := by
  have hj : 0 < J := lt_of_lt_of_le (by norm_num) h.ratio
  exact ⟨(le_div_iff₀ hj).mpr h.scale,div_le_div_of_nonneg_left
    (le_trans (by norm_num) h.large) (by norm_num) h.ratio⟩

theorem empty (f : Point 2 → ℝ) (y : Point 2) (hy : ‖y‖ ≤ L/10^6) :
    F.removed (L/J) (siteAt F c) f y = 0 := by
  have hh := norm_le_norm_sub_add (F.position (siteAt F c)) y
  rw [norm_sub_rev] at hh
  rw [Frame.removed,Insertion.cut_zero (lt_of_lt_of_le (by norm_num) h.radius.1) ?_,mul_zero]
  linarith only [hh,h.depth.1,h.large,hy,h.radius.2]

theorem full (f : Point 2 → ℝ) (y : Point 2) (hy : ‖y-c‖ ≤ L/(10*J)) :
    F.removed (L/J) (siteAt F c) f y = f y := by
  have hh := dist_triangle_right y (F.position (siteAt F c)) c
  rw [← dist_eq_norm] at hy
  rw [mul_comm (10:ℝ),div_mul_eq_div_div] at hy
  rw [Frame.removed,Insertion.cut_one (lt_of_lt_of_le (by norm_num) h.radius.1) ?_,mul_one]
  rw [← dist_eq_norm]
  linarith only [hh,h.near,hy,h.radius.1]

theorem small : Window F (L/8) := ⟨h.length,by linarith only [h.large],h.smooth⟩

theorem big : Window F (10^12*L) := ⟨h.length,by linarith only [h.large],h.smooth⟩

theorem annulus : siteAt F c ∈ Count.annulus (Count.inner (exp F.t) (L/8)) := by
  have h₁ := mul_le_mul_of_nonneg_right h.depth.1 (exp_pos F.t).le
  have h₂ := mul_le_mul_of_nonneg_right h.depth.2 (exp_pos F.t).le
  rw [Frame.position_norm,div_mul_cancel₀ _ (exp_pos _).ne'] at h₁ h₂
  rw [Count.mem_annulus,mem_box_norm,Nat.cast_mul,Nat.cast_ofNat]
  constructor
  · linarith only [h₂,h.small.inner.2.2,h.small.large]
  linarith only [h₁,h.small.inner.2.1,mul_le_mul_of_nonneg_right h.large (exp_pos F.t).le,
    exp_pos F.t]

theorem outer : 4096*Count.inner (exp F.t) (L/8) ≤ screen F (10^12*L) := by
  apply Nat.mul_le_mul_left
  unfold Count.inner
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith only [h.large]) (exp_pos _).le)

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Joint
end
