module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Ring

/-! The weighted divergence operator for a finite noisy record,
`center/leave.md` and `anisotropy/virtual.md`. The diagonal conductance
`A i` includes the density of the record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory
open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def D (i : ι) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

def divergence (A : ι → (ι → ℝ) → ℝ) (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, D i (fun y => A i y * D i ψ y) x

def L (ρ : (ι → ℝ) → ℝ) (A : ι → (ι → ℝ) → ℝ) (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  -divergence A ψ x / ρ x

variable {f g : (ι → ℝ) → ℝ}

theorem continuous_D (hf : ContDiff ℝ 1 f) (i : ι) : Continuous (D i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem smooth_D (hf : ContDiff ℝ ∞ f) (i : ι) : ContDiff ℝ ∞ (D i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

omit [Fintype ι] in
theorem compact_D (hf : HasCompactSupport f) (i : ι) : HasCompactSupport (D i f) :=
  (hf.fderiv ℝ).comp_left (g := fun a : (ι → ℝ) →L[ℝ] ℝ => a (Pi.single i 1)) rfl

theorem D_mul (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : ι) (x : ι → ℝ) :
    D i (fun y => f y * g y) x = D i f x * g x + f x * D i g x := by
  simp only [D, fderiv_fun_mul (hf x) (hg x), add_apply,
    smul_apply, smul_eq_mul]
  ring

theorem D_sub (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : ι) (x : ι → ℝ) :
    D i (fun y => f y - g y) x = D i f x - D i g x := by
  simp only [D, fderiv_fun_sub (hf x) (hg x), sub_apply]

theorem D_reflect (hf : Differentiable ℝ f) (i : ι) (x y : ι → ℝ) :
    D i (fun z => f (x-z)) y = -D i f (x-y) := by
  have he := (hf (x-y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
  unfold D
  rw [show fderiv ℝ (fun z => f (x-z)) y = _ from he.fderiv]
  simp

theorem ibp (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g) (i : ι) :
    ∫ x, f x * D i g x = -∫ x, D i f x * g x := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := Pi.single i 1)
    (((continuous_D hf i).mul hg.continuous).integrable_of_hasCompactSupport hk.mul_left)
    ((hf.continuous.mul (continuous_D hg i)).integrable_of_hasCompactSupport (compact_D hk i).mul_left)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hk.mul_left)
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hg.differentiable one_ne_zero x)

theorem integral_D (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) (i : ι) :
    ∫ x, D i f x = 0 := by
  have h := ibp (f := fun _ => 1) contDiff_const hf hk i
  simpa only [D, fderiv_const_apply, zero_apply, one_mul, zero_mul,
    integral_zero, neg_zero] using h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end
