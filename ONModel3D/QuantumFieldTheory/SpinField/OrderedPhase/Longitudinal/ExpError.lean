module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith

/-! The squared exponential error in longitudinal-zero/sparse.md, (3).
The two exponential moments also give integrability of the squared error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory Filter
open scoped Topology

theorem exp_sub_one_sq_le (u : ℝ) :
    (Real.exp u - 1)^2 ≤ Real.exp (2 * u) + Real.exp (-2 * u) - 2 := by
  rw [two_mul, Real.exp_add]
  linarith only [Real.add_one_le_exp u, Real.add_one_le_exp (-2 * u)]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {Y : Ω → ℝ} {a : ℝ}

theorem integrable_exp_sub_one_sq
    (hpi : Integrable (fun x => Real.exp (2 * Y x)) μ)
    (hni : Integrable (fun x => Real.exp (-2 * Y x)) μ) :
    Integrable (fun x => (Real.exp (Y x) - 1)^2) μ := by
  have hm : AEMeasurable (fun x => Real.exp (Y x)) μ := by
    refine hpi.aemeasurable.sqrt.congr (ae_of_all _ fun x => ?_)
    change Real.sqrt (Real.exp (2 * Y x)) = Real.exp (Y x)
    rw [two_mul, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  refine ((hpi.add hni).sub (integrable_const 2)).mono'
    ((hm.sub aemeasurable_const).pow_const _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact exp_sub_one_sq_le _

theorem integral_exp_sub_one_sq_le
    (hpi : Integrable (fun x => Real.exp (2 * Y x)) μ)
    (hni : Integrable (fun x => Real.exp (-2 * Y x)) μ)
    (hp : (∫ x, Real.exp (2 * Y x) ∂μ) ≤ Real.exp a)
    (hn : (∫ x, Real.exp (-2 * Y x) ∂μ) ≤ Real.exp a) :
    (∫ x, (Real.exp (Y x) - 1)^2 ∂μ) ≤ 2 * (Real.exp a - 1) := by
  calc
    _ ≤ ∫ x, Real.exp (2 * Y x) + Real.exp (-2 * Y x) - 2 ∂μ :=
      integral_mono (integrable_exp_sub_one_sq μ hpi hni)
        ((hpi.add hni).sub (integrable_const 2)) fun x => exp_sub_one_sq_le (Y x)
    _ ≤ _ := by
      have hi : Integrable (fun x => Real.exp (2 * Y x) + Real.exp (-2 * Y x)) μ :=
        hpi.add hni
      rw [integral_sub hi (integrable_const _), integral_add hpi hni,
        integral_const, probReal_univ, one_smul]
      linarith only [hp, hn]

theorem tendsto_integral_exp_sub_one_sq {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    {Y : ι → Ω → ℝ} (K : ℝ) (ha : Tendsto a l (𝓝 0))
    (h : ∀ᶠ i in l, Integrable (fun x => Real.exp (2 * Y i x)) μ ∧
      Integrable (fun x => Real.exp (-2 * Y i x)) μ ∧
      (∫ x, Real.exp (2 * Y i x) ∂μ) ≤ Real.exp (K * a i) ∧
      (∫ x, Real.exp (-2 * Y i x) ∂μ) ≤ Real.exp (K * a i)) :
    Tendsto (fun i => ∫ x, (Real.exp (Y i x) - 1)^2 ∂μ) l (𝓝 0) := by
  have ht := ((ha.const_mul K).rexp.sub_const 1).const_mul 2
  rw [mul_zero, Real.exp_zero, sub_self, mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun i => integral_nonneg fun _ => sq_nonneg _)
    ?_ ht
  filter_upwards [h] with i hi
  exact integral_exp_sub_one_sq_le μ hi.1 hi.2.1 hi.2.2.1 hi.2.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
