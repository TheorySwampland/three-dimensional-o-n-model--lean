module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Curry
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Positivity

/-! Smooth scalar functions act smoothly on continuous functions on
a compact set. The derivative is pointwise multiplication. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Filter
open scoped Topology ContDiff

namespace Response

variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Type} [TopologicalSpace K] [CompactSpace K]

variable {f : ℝ → ℝ}

def lift (K : Type) [TopologicalSpace K] (h : ContDiff ℝ ∞ f) (u : C(K,ℝ)) : C(K,ℝ) :=
  ⟨fun k => f (u k),h.continuous.comp u.continuous⟩

theorem continuous_lift (h : ContDiff ℝ ∞ f) : Continuous (lift K h) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (h.continuous.comp
    (continuous_fst.eval continuous_snd))

theorem lift_deriv (h : ContDiff ℝ ∞ f) (u : C(K,ℝ)) :
    HasFDerivAt (lift K h) (ContinuousLinearMap.mul ℝ _ (lift K
      (contDiff_infty_iff_deriv.mp h).2 u)) u := by
  have hh := (contDiff_infty_iff_deriv.mp h).2
  have hc : IsCompact (Metric.closedBall (0:ℝ) (‖u‖+1)) := isCompact_closedBall ..
  have hu := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hh.continuous.continuousOn)
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hd⟩ := hu ε hε
  let d := min r 1
  have hp : 0 < d := lt_min hr one_pos
  filter_upwards [Metric.ball_mem_nhds u hp] with v hv
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr fun k => ?_
  have hkv : dist (v k) (u k) < d := by
    rw [Metric.mem_ball,dist_eq_norm] at hv
    rw [dist_eq_norm]
    exact ((v-u).norm_coe_le_norm k).trans_lt hv
  let g := fun y : ℝ => ContinuousLinearMap.mul ℝ ℝ (deriv f y)
  have ha (y : ℝ) : HasFDerivAt f (g y) y := by
    have hy := ((contDiff_infty_iff_deriv.mp h).1 y).hasDerivAt.hasFDerivAt
    refine hy.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun z => mul_comm _ _
  have hw (y : ℝ) (hy : y ∈ Metric.ball (u k) d) : ‖g y - g (u k)‖ ≤ ε := by
    have hku := u.norm_coe_le_norm k
    have h₁ : y ∈ Metric.closedBall 0 (‖u‖+1) := by
      rw [mem_closedBall_zero_iff]
      exact (norm_le_norm_add_const_of_dist_le ((Metric.mem_ball.mp hy).le.trans
        (min_le_right ..))).trans (add_le_add_left hku 1)
    have h₂ : u k ∈ Metric.closedBall 0 (‖u‖+1) :=
      mem_closedBall_zero_iff.mpr (hku.trans (le_add_of_nonneg_right zero_le_one))
    have h₃ := hd y h₁ (u k) h₂ ((Metric.mem_ball.mp hy).trans_le (min_le_left ..))
    rw [dist_eq_norm] at h₃
    unfold g
    rw [← map_sub]
    exact (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℝ _).trans h₃.le
  exact ((convex_ball (u k) d).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z _ => (ha z).hasFDerivWithinAt) hw (Metric.mem_ball_self hp) hkv).trans
    (mul_le_mul_of_nonneg_left ((v-u).norm_coe_le_norm k) hε.le)

private theorem mul_op {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A]
    {n : ℕ} {b : A → A} (hb : ContDiff ℝ n b) :
    ContDiff ℝ n (ContinuousLinearMap.mul ℝ A ∘ b) :=
  (ContinuousLinearMap.mul ℝ A).contDiff.comp hb

theorem lift_order (n : ℕ) (h : ContDiff ℝ ∞ f) : ContDiff ℝ n (lift K h) := by
  induction n generalizing f with
  | zero => exact contDiff_zero.mpr (continuous_lift h)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (lift_deriv h x).differentiableAt,by simp,?_⟩
    have hh := (contDiff_infty_iff_deriv.mp h).2
    rw [show fderiv ℝ (lift K h) = ContinuousLinearMap.mul ℝ _ ∘ lift K hh from
      funext fun x => (lift_deriv h x).fderiv]
    exact mul_op (A := C(K,ℝ)) (ih hh)

theorem smooth_lift (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lift K h) :=
  contDiff_infty.mpr fun n => lift_order n h

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
