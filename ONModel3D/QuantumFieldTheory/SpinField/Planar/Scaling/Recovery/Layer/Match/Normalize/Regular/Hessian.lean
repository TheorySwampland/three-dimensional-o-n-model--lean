module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! A twice continuously differentiable function away from the
origin which is constant on positive rays has uniformly bounded
second derivative outside the unit ball. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Regular

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {s : ℝ}

theorem homogeneous_derivative (h : ∀ s : ℝ, 0 < s → ∀ x, f (s • x) = f x)
    (hs : 0 < s) (x : E) :
    fderiv ℝ f x = s • fderiv ℝ f (s • x) := by
  have he : (fun y => f (s • y)) = f := funext (h s hs)
  exact (congrArg (fun g => fderiv ℝ g x) he.symm).trans (fderiv_comp_smul s)

theorem homogeneous_second (h : ∀ s : ℝ, 0 < s → ∀ x, f (s • x) = f x)
    (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ 2 f x) (hs : 0 < s) (hx : x ≠ 0) :
    fderiv ℝ (fderiv ℝ f) x = s^2 • fderiv ℝ (fderiv ℝ f) (s • x) := by
  have he : fderiv ℝ f = fun y => s • fderiv ℝ f (s • y) :=
    funext (homogeneous_derivative h hs)
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ f (s • y)) x := by
    have h₁ : ContDiffAt ℝ 1 (fderiv ℝ f) (s • x) :=
      (hc _ (smul_ne_zero hs.ne' hx)).fderiv_right (by norm_num)
    exact (h₁.differentiableAt one_ne_zero).comp x (differentiableAt_id.const_smul s)
  calc
    _ = fderiv ℝ (fun y => s • fderiv ℝ f (s • y)) x :=
      congrArg (fun g => fderiv ℝ g x) he
    _ = _ := by rw [fderiv_fun_const_smul hd,fderiv_comp_smul,smul_smul,sq]

theorem bounded [FiniteDimensional ℝ E]
    (h : ∀ s : ℝ, 0 < s → ∀ x, f (s • x) = f x)
    (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ 2 f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 1 ≤ ‖x‖ → ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C := by
  have hd : ContinuousOn (fderiv ℝ (fderiv ℝ f)) (Metric.sphere (0:E) 1) := by
    intro x hx
    have hn : x ≠ 0 := by
      intro he
      simp [he] at hx
    have h₁ : ContDiffAt ℝ 1 (fderiv ℝ f) x := (hc x hn).fderiv_right (by norm_num)
    exact (h₁.fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_sphere (0:E) 1).exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ f)) (by exact hd)
  refine ⟨max 0 C,le_max_left _ _,fun x hx => ?_⟩
  have hp : 0 < ‖x‖ := zero_lt_one.trans_le hx
  have he : ‖x‖⁻¹ • x ∈ Metric.sphere (0:E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne']
  rw [homogeneous_second h hc (inv_pos.mpr hp) (norm_pos_iff.mp hp)]
  let H := fderiv ℝ (fderiv ℝ f) (‖x‖⁻¹ • x)
  have hb : ‖H‖ ≤ max 0 C := (hC _ he).trans (le_max_right _ _)
  have hr := pow_le_one₀ (n := 2) (by positivity : 0 ≤ ‖x‖⁻¹) (inv_le_one_of_one_le₀ hx)
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_left _ _) fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (le_max_left _ _) (norm_nonneg _))
    fun v => ?_
  change ‖(‖x‖⁻¹ ^ 2) • (H u v)‖ ≤ max 0 C * ‖u‖ * ‖v‖
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans ((H u).le_opNorm v |>.trans
    (mul_le_mul_of_nonneg_right ((H.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Regular
