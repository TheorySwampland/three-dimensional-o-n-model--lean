module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Cylinder
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Back
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! After transfer, a fixed-depth digit truncation controls a row
in norm. The matrix approximation itself is law independent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data block layer block_mono)
open Equator.Plane.Bridge (Config Row hit)
open Length (Band)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open scoped Topology InnerProductSpace

open Light.Edge (Smooth Reduced budget budget_nonneg)

variable (β : Band) (p : Index)

def back : Wave.Layer p →L[ℂ] Whole β :=
  (step β).comp (restrict β p).adjoint

theorem back_le (x : Wave.Layer p) : ‖back β p x‖ ≤ ‖x‖ := by
  rw [back,ContinuousLinearMap.comp_apply]
  refine ((step β).le_opNorm _).trans ((mul_le_of_le_one_left
    (norm_nonneg _) (step_norm β)).trans ?_)
  exact ((restrict β p).adjoint.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (back_bound β p))

theorem back_inner (u : Whole β) (x : Wave.Layer p) :
    ⟪u,back β p x⟫_ℂ = ⟪restrict β p (step β u),x⟫_ℂ := by
  rw [back,ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  rw [← ContinuousLinearMap.star_eq_adjoint,(step_positive β).isSelfAdjoint]

theorem back_dist (x y : Wave.Layer p) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ u : Whole β, ‖⟪restrict β p (step β u),x⟫_ℂ -
      ⟪restrict β p (step β u),y⟫_ℂ‖ ≤ C * ‖u‖) :
    ‖back β p x - back β p y‖ ≤ C := by
  refine Light.Edge.dual_distance _ _ hc fun u => ?_
  rw [back_inner,back_inner]
  exact h u

theorem back_diff (M : Wave.Layer p →L[ℂ] Wave.Layer p) {K : ℝ} (hM : ‖M‖ ≤ K)
    (x y : Wave.Layer p) :
    ‖back β p (M x) - back β p (M y)‖ ≤ K * ‖x-y‖ := by
  rw [← map_sub,← map_sub]
  exact (back_le β p _).trans ((M.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _)))

theorem back_replace (M N : Wave.Layer p →L[ℂ] Wave.Layer p) {K : ℝ} (hM : ‖M‖ ≤ K)
    (hN : ‖N‖ ≤ K) (x y : Wave.Layer p) {C : ℝ}
    (h : ‖back β p (M y) - back β p (N y)‖ ≤ C) :
    ‖back β p (M x) - back β p (N x)‖ ≤ 2*K*‖x-y‖ + C := by
  have h' := back_diff β p N hN x y
  rw [norm_sub_rev] at h'
  refine (norm_sub_le_norm_sub_add_norm_sub _ (back β p (M y)) _).trans ?_
  refine (add_le_add (back_diff β p M hM x y)
    ((norm_sub_le_norm_sub_add_norm_sub _ (back β p (N y)) _).trans
      (add_le_add h h'))).trans_eq ?_
  ring

variable {B : Finset Sweep.Site} {d : ℕ} {p : Index}

theorem reduced_back
    {K : ℝ} (hk : 0 ≤ K) {X Y : Wave.Layer p →L[ℂ] Wave.Layer p}
    (h : Reduced B d p K X Y) {y : Wave.Layer p} (hy : Smooth B d p y 1) :
    ‖back β p (X y) - back β p (Y y)‖ ≤ 4*K*budget B d := by
  refine back_dist β p _ _ (mul_nonneg (by positivity) (budget_nonneg B d)) fun u => ?_
  exact (h _ y ‖u‖ 1 (smooth_step β u) hy).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge
end
