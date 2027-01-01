module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Velocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The affine variation has two compact spatial factors. Bound both using one
radius and first derivative bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile (codim)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Series raw Segment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A B C R H K r M : ℝ}
    {F : Frame} {f g u ω b : Point 2 → ℝ} {P : Pricing F.ν B}
    {J : (Point 2 → ℝ) → ℝ → ℝ}

open Equator.Quiet.Profile.Transport
variable {a : Velocity}

structure Stem (R H : ℝ) (f : Point 2 → ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  support : ∀ x, ‖x‖ > R → f x = 0
  bound : ∀ x, |f x| ≤ H
  slope : ∀ x y, |f x - f y| ≤ H * dist x y

theorem Stem.nonneg (h : Stem R H f) : 0 ≤ H := (abs_nonneg _).trans (h.bound 0)

theorem Stem.signal (h : Stem R H f) : Signal R H f := by
  have hc : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:Point 2) R) fun x hx => ?_
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun he => hx (h.support x he)
  exact ⟨⟨h.smooth.continuous.integrable_of_hasCompactSupport hc,hc⟩,h.support,h.bound⟩

def motion (R : ℝ) := 5 * R^2

structure Motion (R : ℝ) (a : Velocity) : Prop where
  value : ∀ x, ‖x‖ ≤ R → ‖a.value x‖ ≤ motion R
  weight : ∀ x, ‖x‖ ≤ R → |a.weight x| ≤ motion R

theorem dilation (hR : 1 ≤ R) {o : Point 2} (ho : ‖o‖ ≤ R) :
    Motion R (Ward.dilation o) := by
  have hr := pow_le_pow_right₀ hR (by norm_num : 1 ≤ (2:ℕ))
  rw [pow_one] at hr
  constructor
  · intro x hx
    rw [Ward.dilation_value,motion]
    linarith only [hR,hr,ho,hx,norm_add_le o x]
  intro x _
  rw [Ward.dilation_weight,motion,abs_one]
  linarith only [hr,hR]

theorem special (hR : 1 ≤ R) (i : Fin 3) : Motion R (Ward.special i) := by
  have hr := zero_le_one.trans hR
  have hb (x : Point 2) (hx : ‖x‖ ≤ R) (j : Fin 3) : |x j| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x j).trans hx
  constructor
  · intro x hx
    rw [Ward.special_value,pi_norm_le_iff_of_nonneg (by unfold motion; positivity)]
    intro j
    have he : ∑ k, x k^2 ≤ 3*R^2 := by
      refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => R^2)
        (fun k _ => ?_)).trans_eq (by simp)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb x hx k) _
    rw [Real.norm_eq_abs,Velocity.quadratic,motion]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (two_pos : (0:ℝ)<2)]
    have hj : 2 * |x i| * |x j| ≤ 2*R*R := by gcongr <;> exact hb x hx _
    split
    · rw [abs_of_nonneg (Finset.sum_nonneg (fun k _ => sq_nonneg (x k)))]
      linarith only [he,hj]
    rw [abs_zero]
    linarith only [hj,sq_nonneg R]
  intro x hx
  rw [Ward.special_weight,abs_mul,abs_of_pos (two_pos : (0:ℝ)<2),motion]
  have hl := pow_le_pow_right₀ hR (by norm_num : 1 ≤ (2:ℕ))
  rw [pow_one] at hl
  linarith only [hb x hx i,hl,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
