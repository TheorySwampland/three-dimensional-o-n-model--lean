module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ramp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Multiply by a smooth window to extend each ramp by zero beyond
the local parameter cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)

open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

open Equator.Quiet.Profile.Insertion (cut_zero cut_smooth cut_mem)

def weight (z x : Point 2) := Axis.ramp x z * cut (1/4) x

theorem weight_zero (z : Point 2) (hx : 1 ≤ ‖x‖) : weight z x = 0 := by
  rw [weight,cut_zero (by norm_num : (0:ℝ)<1/4) (by linarith only [hx]),mul_zero]

theorem weight_bound (hz : ‖z‖ ≤ 1) (x : Point 2) : |weight z x| ≤ 8 := by
  by_cases hx : 1 ≤ ‖x‖
  · rw [weight_zero z hx,abs_zero]; norm_num
  have he := cut_mem (1/4) x
  rw [weight,abs_mul,abs_of_nonneg he.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) he.2).trans (ramp_bound (le_of_not_ge hx) hz)

def UniformWeight (C : ℝ) :=
  ∀ z : Point 2, ‖z‖ ≤ 1 → ∀ x y, |weight z x-weight z y| ≤ C*‖x-y‖

theorem uniform_weight : ∃ C ≥ (1:ℝ), UniformWeight C := by
  obtain ⟨K,hK⟩ := (cut_smooth (1/4)).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall (0:Point 2) 2) (isCompact_closedBall ..)
  have ht := K.coe_nonneg
  refine ⟨8*K+12,by linarith only [ht],?_⟩
  intro z hz
  have hd (x : Point 2) : |cut (1/4) x| ≤ 1 := by
    rw [abs_of_nonneg (cut_mem _ _).1]
    exact (cut_mem _ _).2
  have hb {x y : Point 2} (hx : ‖x‖ ≤ 1) (hy : 1 ≤ ‖y‖) :
      |weight z x-weight z y| ≤ (8*K+12)*‖x-y‖ := by
    rw [weight_zero z hy,sub_zero]
    rcases le_total ‖y‖ 2 with h|h
    · have hi := hK.dist_le_mul x (by simpa only [mem_closedBall,dist_zero_right] using
        (hx.trans one_le_two)) y (by simpa only [mem_closedBall,dist_zero_right] using h)
      rw [Real.dist_eq,dist_eq_norm,cut_zero (by norm_num : (0:ℝ)<1/4)
        (by linarith only [hy] : 4*(1/4:ℝ) ≤ ‖y‖),sub_zero] at hi
      rw [weight,abs_mul]
      linarith only [mul_le_mul (ramp_bound hx hz) hi (abs_nonneg _) (by norm_num),norm_nonneg (x-y)]
    have hm := norm_le_norm_add_norm_sub x y
    linarith only [hm,h,hx,weight_bound hz x,mul_nonneg ht (norm_nonneg (x-y))]
  intro x y
  rcases le_total ‖x‖ 1 with hx|hx
  · rcases le_total ‖y‖ 1 with hy|hy
    · have hi := hK.dist_le_mul x (by simpa only [mem_closedBall,dist_zero_right] using
        (hx.trans one_le_two)) y (by simpa only [mem_closedBall,dist_zero_right] using
          (hy.trans one_le_two))
      rw [Real.dist_eq,dist_eq_norm] at hi
      exact (product_change (ramp_bound hx hz) (hd y) (ramp_diff hx hy hz) hi).trans_eq (by ring)
    exact hb hx hy
  rcases le_total ‖y‖ 1 with hy|hy
  · rw [abs_sub_comm,norm_sub_rev]; exact hb hy hx
  rw [weight_zero z hx,weight_zero z hy,sub_zero,abs_zero]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
