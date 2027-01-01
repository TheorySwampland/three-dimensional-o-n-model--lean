module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Bound the error of the uncorrected microscopic input by the
same single-cell defect, simultaneously for every grid size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

namespace Tower

variable {V E W X Z : Type*} [Fintype X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {K C : ℝ}

variable (s : Site V W X Z K) (q : W →L[ℝ] E) (j : E →L[ℝ] W)

theorem Site.defect : ‖1-(s.Q q).comp (s.S j)‖ ≤ ‖1-q.comp j‖ := by
  have he : 1-(s.Q q).comp (s.S j) = bundle (fun _ : X => 1-q.comp j) := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [_root_.sub_apply,ContinuousLinearMap.comp_apply,Site.Q,Site.S,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,s.retract]
    rfl
  rw [he]
  exact bundle_bound (norm_nonneg _) (fun _ => le_rfl)

theorem Site.error (hk : 0 ≤ K) (hj : ‖j‖ ≤ K) :
    ‖s.S j‖ * (‖1-(s.Q q).comp (s.S j)‖ * 2) ≤ K^2 * (‖1-q.comp j‖ * 2) :=
  mul_le_mul (s.norm_S j hk hj) (mul_le_mul_of_nonneg_right (s.defect q j) two_pos.le)
    (by positivity) (sq_nonneg _)

theorem defect_limit {I : Type*} {f : Filter I} {J : I → E →L[ℝ] W}
    (h : Tendsto J f (𝓝 j)) (hj : ∀ y, q (j y) = y) :
    Tendsto (fun i => ‖1-q.comp (J i)‖) f (𝓝 0) := by
  have he : q.comp j = 1 := ContinuousLinearMap.ext hj
  have ht := (ContinuousLinearMap.compL ℝ E W E q).continuous.continuousAt.tendsto.comp h
  change Tendsto (fun i => q.comp (J i)) f (𝓝 (q.comp j)) at ht
  rw [he] at ht
  simpa only [sub_self,norm_zero] using (ht.const_sub 1).norm

theorem eventually_exact {I : Type*} {f : Filter I} {J : I → E →L[ℝ] W}
    (h : Tendsto J f (𝓝 j)) (hj : ∀ y, q (j y) = y)
    (hK : ‖j‖ < K) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in f, ‖J i‖ ≤ K ∧ ‖1-q.comp (J i)‖ ≤ 1/2 ∧
      K^2 * (‖1-q.comp (J i)‖ * 2) ≤ e := by
  have h₀ := defect_limit q j h hj
  have h₁ := (h₀.mul_const 2).const_mul (K^2)
  rw [zero_mul,mul_zero] at h₁
  exact (h.norm.eventually_le_const hK).and ((h₀.eventually_le_const (by norm_num)).and
    (h₁.eventually_le_const he))

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
