module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Regular.Hessian
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Linarith

/-! Restrict a smooth homogeneous map to the affine plane with
first coordinate one. The entire plane stays outside the unit
ball, so the mean value theorem gives one Lipschitz constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Regular

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ × E → ℝ}

theorem restriction (h : ∀ s : ℝ, 0 < s → ∀ x, f (s • x) = f x)
    (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ 2 f x) :
    ∃ C : ℝ, 0 ≤ C ∧ Differentiable ℝ (fun x => f (1,x)) ∧ ∀ x y,
      ‖fderiv ℝ (fun z => f (1,z)) x - fderiv ℝ (fun z => f (1,z)) y‖ ≤ C*‖x-y‖ := by
  obtain ⟨C,hC,hu⟩ := bounded h hc
  let U := {p : ℝ × E | 1 ≤ p.1}
  have hn (x : ℝ × E) (hx : x ∈ U) : 1 ≤ ‖x‖ := by
    rw [Prod.norm_def,Real.norm_eq_abs]
    exact (show 1 ≤ x.1 from hx).trans ((le_abs_self _).trans (le_max_left _ _))
  have hi (x : ℝ × E) (hx : x ∈ U) :=
    hc x (norm_pos_iff.mp (zero_lt_one.trans_le (hn _ hx)))
  have hd (x : E) : HasFDerivAt (fun z => f (1,z))
      ((fderiv ℝ f (1,x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    ((hi (1,x) (show (1:ℝ) ≤ 1 from le_rfl)).differentiableAt (by norm_num)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right _ _)
  refine ⟨C,hC,fun x => (hd x).differentiableAt,?_⟩
  have hv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change 1 ≤ a*x.1+b*y.1
    linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ x.1 from hx) ha,
      mul_le_mul_of_nonneg_left (show 1 ≤ y.1 from hy) hb,hab]
  have hh (x : ℝ × E) (hx : x ∈ U) : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hi _ hx).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  intro x y
  have hp := hv.norm_image_sub_le_of_norm_fderiv_le hh
    (fun z hz => hu z (hn z hz)) (show ((1:ℝ),y) ∈ U from (show (1:ℝ) ≤ 1 from le_rfl))
    (show ((1:ℝ),x) ∈ U from (show (1:ℝ) ≤ 1 from le_rfl))
  rw [Prod.norm_def] at hp
  simp only [Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_right (norm_nonneg _)] at hp
  rw [(hd x).fderiv,(hd y).fderiv,← ContinuousLinearMap.sub_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ..)).trans hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Regular
