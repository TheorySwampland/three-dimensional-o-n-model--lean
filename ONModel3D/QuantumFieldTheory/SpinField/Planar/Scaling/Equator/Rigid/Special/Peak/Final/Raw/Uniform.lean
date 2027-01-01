module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Compact
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A common size and Lipschitz constant for all centered kernels.
Only the input parameters vary in the difference estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

variable {t s u : ℝ} {x y q z : Point 2}

open Metric

def UniformForm (C : ℝ) :=
  ∀ v ∈ suitable, ∀ p, |form v p| ≤ C ∧ ∀ w ∈ suitable, |form v p-form w p| ≤ C*dist v w

theorem uniform_form : ∃ C : ℝ, 1 ≤ C ∧ UniformForm C := by
  let S := suitable ×ˢ closedBall (0:Point 2) 768
  let f := Function.uncurry form
  have hs : IsCompact S := (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_closedBall _ _))).prod (isCompact_closedBall _ _)
  have hc : Convex ℝ S := ((convex_Icc ..).prod ((convex_Icc ..).prod
    (convex_closedBall _ _))).prod (convex_closedBall _ _)
  have hd : ContDiffOn ℝ 1 f S := fun _ hv => (form_smooth hv.1 _).contDiffWithinAt
  obtain ⟨K,hK⟩ := hd.exists_lipschitzOnWith one_ne_zero hc hs
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hd.continuousOn
  let C := max 1 (max B K)
  have h₁ : 1 ≤ C := le_max_left ..
  have h₂ : B ≤ C := (le_max_left ..).trans (le_max_right ..)
  have h₃ : (K:ℝ) ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,h₁,?_⟩
  intro v hv p
  by_cases hp : 768 ≤ ‖p‖
  · rw [form_zero hv hp,abs_zero]
    refine ⟨zero_le_one.trans h₁,fun w hw => ?_⟩
    rw [form_zero hw hp,sub_zero,abs_zero]
    exact mul_nonneg (zero_le_one.trans h₁) dist_nonneg
  have hh : p ∈ closedBall (0:Point 2) 768 := by
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_ge hp
  have hv' : (v,p) ∈ S := ⟨hv,hh⟩
  refine ⟨(Real.norm_eq_abs _).ge.trans ((hB _ hv').trans h₂),?_⟩
  intro w hw
  have he := hK.dist_le_mul (v,p) hv' (w,p) ⟨hw,hh⟩
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at he
  rw [← Real.dist_eq]
  exact he.trans (mul_le_mul_of_nonneg_right h₃ dist_nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
