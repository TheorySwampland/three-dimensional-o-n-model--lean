module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Shell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum only the bands beyond the active scale, preserving the full partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H J K L M N P R T U a b d k p q s u v w ε : ℝ}

namespace Core

open Source.Tail.Outer (field)
open Source.Tail.Center (signal)
variable {B₀ W : ℝ} {n m v₀ : ℕ}
    (h : Core F R z f X Y B C H M P)
    (e : Center.Chain F (field F R z f) X Y z B₀ M (F.mass f) L P p W D R T n m v₀)
include h e

theorem increment (ha : Price.Rate A) (hc : 1 ≤ C) (hs : R^(1/2:ℝ) ≤ s)
    (hw : w ∈ Icc s (2*s)) :
    |signal F (field F R z f) X Y z w - signal F (field F R z f) X Y z s| ≤
      D*M*(A*P*C)*F.mass f*s^(-(1:ℝ)) := by
  have ht := (one_le_rpow h.big (by norm_num : (0:ℝ) ≤ 1/2)).trans hs
  have a : Center.Window F s := ⟨h.placement.length,ht,h.placement.smooth⟩
  obtain ⟨I,hI,hi⟩ := h.shell ha hc hs hw
  have hf := h.positive.removed F s 0
  have hp := e.price.mul e.room (Frame.site_nonneg h.smooth.1 hf.nonneg) a.center hI
    (h.charged.inner s ht) hi
  have hm := Frame.paid_mean h.law h.smooth.1 hf.toCompactSource hf.nonneg hp
  have hj := e.center.mass_bound h.law h.smooth.1 s
  have h₁ := zero_lt_one.trans_le (Frame.mass_one h.law h.smooth.1 hf.toCompactSource hf.nonneg)
  change |Expansion.raw _ _ _ / F.mass _| ≤ _ at hm
  rw [abs_div,abs_of_pos h₁,div_le_iff₀ h₁] at hm
  rw [e.difference,signal,mul_right_comm X,mul_assoc X]
  exact (hm.trans (mul_le_mul_of_nonneg_left hj hp.nonneg)).trans_eq (by ring)

theorem shell_sum (ha : Price.Rate A) (hc : 1 ≤ C) :
    |Expansion.raw F (field F R z f) (X * shift z Y) -
      signal F (field F R z f) X Y z (R^(1/2:ℝ))| ≤
      Center.total * (D*M*(A*P*C)*F.mass f*R^(-(1/2:ℝ))) := by
  let k := R^(1/2:ℝ)
  have hk : 1 ≤ k := one_le_rpow h.big (by norm_num)
  have hp := zero_lt_one.trans_le hk
  obtain ⟨u,hu,he⟩ := Outer.finish h.positive.toCompactSource F hk
  have hD := e.price.pos
  have hM := h.charged.here.nonneg
  have hP := (prediction_nonneg ..).trans h.price
  have hA := ha.pos
  have hJ := h.unit_mass
  let K := D*M*(A*P*C)*F.mass f
  have hK : 0 ≤ K := by unfold K; positivity
  let G := signal F (field F R z f) X Y z
  have h₁ : |G (u*k) - G k| ≤ Center.total * (K*k^(-(1:ℝ))) := by
    refine Center.accumulate (f := fun x => G (x*k)-G k) hu (by positivity) ?_ ?_
    · rw [one_mul,sub_self,abs_zero]
      positivity
    intro x hx y hy _
    rw [sub_sub_sub_cancel_right]
    have hi := zero_lt_one.trans_le hx.1
    have hh := h.increment e ha hc (le_mul_of_one_le_left hp.le hx.1) (w := y*k)
      ⟨mul_le_mul_of_nonneg_right hy.1 hp.le,by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hy.2 hp.le⟩
    rw [mul_rpow hi.le hp.le] at hh
    exact hh.trans ((le_of_eq (by unfold K; ring)).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hx.1 (by norm_num : -(1:ℝ) ≤ -1/8))
      (by positivity : 0 ≤ K*k^(-(1:ℝ)))))
  have heq : k^(-(1:ℝ)) = R^(-(1/2:ℝ)) := by
    rw [show k = R^(1/2:ℝ) by rfl,← rpow_mul (zero_le_one.trans h.big)]
    norm_num
  rw [heq] at h₁
  unfold G signal at h₁
  rw [he] at h₁
  exact h₁

end Core

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
