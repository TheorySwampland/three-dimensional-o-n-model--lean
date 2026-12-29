module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Smooth
import Mathlib.Tactic.Ring

/-! # Transfer a two-sided coefficient estimate to the whole-plane norm -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config hit)
open NonGaussian (betaChi)
open Light.Plane

variable {ν : ProbabilityMeasure Config}

variable (hν : IsFreeBoundaryState betaChi ν) (p : Index)

def back : Wave.Layer p →L[ℂ] Whole ν :=
  (step hν).comp (restrict ν p).adjoint

theorem back_le (x : Wave.Layer p) : ‖back hν p x‖ ≤ ‖x‖ := by
  rw [back,ContinuousLinearMap.comp_apply]
  refine ((step hν).le_opNorm _).trans ((mul_le_of_le_one_left
    (norm_nonneg _) (step_norm hν)).trans ?_)
  exact ((restrict ν p).adjoint.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (back_bound ν p))

theorem back_inner (u : Whole ν) (x : Wave.Layer p) :
    ⟪u,back hν p x⟫_ℂ = ⟪restrict ν p (step hν u),x⟫_ℂ := by
  rw [back,ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  rw [← ContinuousLinearMap.star_eq_adjoint,(step_positive hν).isSelfAdjoint]

private theorem dual_distance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ u : H, ‖⟪u,x⟫_ℂ - ⟪u,y⟫_ℂ‖ ≤ C * ‖u‖) : ‖x-y‖ ≤ C := by
  by_cases h₀ : x-y = 0
  · exact (norm_eq_zero.mpr h₀).trans_le hc
  have hu := h (x-y)
  rw [← inner_sub_right,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _),sq] at hu
  exact le_of_mul_le_mul_right hu (norm_pos_iff.mpr h₀)

theorem back_dist (x y : Wave.Layer p) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ u : Whole ν, ‖⟪restrict ν p (step hν u),x⟫_ℂ -
      ⟪restrict ν p (step hν u),y⟫_ℂ‖ ≤ C * ‖u‖) :
    ‖back hν p x - back hν p y‖ ≤ C := by
  refine dual_distance _ _ hc fun u => ?_
  rw [back_inner,back_inner]
  exact h u

theorem back_diff (M : Wave.Layer p →L[ℂ] Wave.Layer p) {K : ℝ} (hM : ‖M‖ ≤ K)
    (x y : Wave.Layer p) :
    ‖back hν p (M x) - back hν p (M y)‖ ≤ K * ‖x-y‖ := by
  rw [← map_sub,← map_sub]
  exact (back_le hν p _).trans ((M.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _)))

theorem back_replace (M N : Wave.Layer p →L[ℂ] Wave.Layer p) {K : ℝ} (hM : ‖M‖ ≤ K)
    (hN : ‖N‖ ≤ K) (x y : Wave.Layer p) {C : ℝ}
    (h : ‖back hν p (M y) - back hν p (N y)‖ ≤ C) :
    ‖back hν p (M x) - back hν p (N x)‖ ≤ 2*K*‖x-y‖ + C := by
  have h' := back_diff hν p N hN x y
  rw [norm_sub_rev] at h'
  refine (norm_sub_le_norm_sub_add_norm_sub _ (back hν p (M y)) _).trans ?_
  refine (add_le_add (back_diff hν p M hM x y)
    ((norm_sub_le_norm_sub_add_norm_sub _ (back hν p (N y)) _).trans
      (add_le_add h h'))).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
