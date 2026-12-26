module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Setup
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Linear
import Mathlib.Tactic.Abel

/-! For fixed total charge p, each mediator a contributes the orientation
count at p/a². The quadratic form is the mass of a square on every
ordered list of bonds. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram

open NonGaussian StatisticalMechanics.PhaseDiagram XY Bridge.Switch

variable {I E : Type} [Fintype I] [Fintype E]

private theorem pair (G : Bridge.Graph I E) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (p a b : XY.Charge I) :
    Mass G J (fun l => Bridge.orient l (p/a^2) * Bridge.orient l (p/b^2))
      (fourier G.charge J (a/b) * fourier G.charge J (p/(a*b))) := by
  have hm := Mass.fourier_product G hJ (p/(a*b)) (a/b)
  have h₁ : p/(a*b) * (a/b) = p/b^2 := by
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul,ofMul_pow]
    abel
  have h₂ : p/(a*b) / (a/b) = p/a^2 := by
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul,ofMul_pow]
    abel
  rw [h₁,h₂,mul_comm (fourier _ _ _)] at hm
  exact hm.congr fun _ => mul_comm ..

theorem graph (G : Bridge.Graph I E) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (p : XY.Charge I) : Orient (fourier G.charge J) p := by
  intro T _ x c
  have hs : Mass G J (fun l => ∑ i, ∑ k,
      c i * Bridge.orient l (p / x i ^ 2) * (c k * Bridge.orient l (p / x k ^ 2)))
      (∑ i, ∑ k, c i * c k * (fourier G.charge J (x i / x k) *
        fourier G.charge J (p / (x i * x k)))) := by
    refine Mass.sum _ fun i _ => Mass.sum _ fun k _ => ?_
    exact ((pair G hJ p (x i) (x k)).const_mul (c i * c k)).congr
      fun _ => mul_mul_mul_comm ..
  refine hs.nonneg hJ fun l => ?_
  rw [← Finset.sum_mul_sum]
  exact mul_self_nonneg _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram
