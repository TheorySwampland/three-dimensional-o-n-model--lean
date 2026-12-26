module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence.Definition
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.NormNum

/-! Symmetry of the mixed derivatives and the cancellation of the third derivatives
in the second variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence

open MeasureTheory Elliptic
open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f g h q ψ : (ι → ℝ) → ℝ}

theorem D_comm (hf : ContDiff ℝ ∞ f) (i j : ι) (x : ι → ℝ) :
    D i (D j f) x = D j (D i f) x := by
  let e (k : ι) : ι → ℝ := Pi.single k 1
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
  change fderiv ℝ (fun y => fderiv ℝ f y (e j)) x (e i) =
    fderiv ℝ (fun y => fderiv ℝ f y (e i)) x (e j)
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using (hf.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)) (e i) (e j)

theorem D_c1 (hf : ContDiff ℝ 2 f) (i : ι) : ContDiff ℝ 1 (D i f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem triple (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (i : ι) (x : ι → ℝ) :
    D i (fun y => f y * g y * h y) x =
      (D i f x * g x + f x * D i g x) * h x + f x * g x * D i h x := by
  have ht : Differentiable ℝ (fun y => f y * g y) := (hf.mul hg).differentiable one_ne_zero
  rw [D_mul ht (hh.differentiable one_ne_zero),
    D_mul (hf.differentiable one_ne_zero) (hg.differentiable one_ne_zero)]

/-- The second variation minus a squared mixed derivative is a sum of divergences. -/
theorem term_eq (hq : ContDiff ℝ 2 q) (hψ : ContDiff ℝ ∞ ψ) (i j : ι) (x : ι → ℝ) :
    term q i j ψ x =
      D i (fun y => D j q y * D j ψ y * D i ψ y) x +
      D i (fun y => q y * D j (D j ψ) y * D i ψ y) x -
      D j (fun y => q y * D i (D j ψ) y * D i ψ y) x +
      q x * D j (D i ψ) x ^ 2 := by
  have hq₁ : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  have h₁ := c1 (smooth_D hψ i)
  have h₂ := smooth_D hψ j
  rw [triple (D_c1 hq j) (c1 h₂) h₁,
    triple hq₁ (c1 (smooth_D h₂ j)) h₁, triple hq₁ (c1 (smooth_D h₂ i)) h₁,
    D_comm h₂ i j, D_comm hψ i j, term]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence
end
