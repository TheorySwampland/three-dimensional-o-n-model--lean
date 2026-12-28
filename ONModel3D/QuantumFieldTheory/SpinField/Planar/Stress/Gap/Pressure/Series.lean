module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Noise.Series
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Real exponential series for a signed reading

For each fixed measure the series can be integrated term by term.
Across different meshes the signed integral of each term is bounded
by an absolute moment in the annular measure.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open MeasureTheory Filter
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F X : Observable} {s : ℕ}
    {C : ℝ}

def term (ν : ProbabilityMeasure (SpinConfiguration 2)) (X F : Observable) (r : ℕ) :=
  pairing ν X (fun σ => F σ ^ r) / (r.factorial : ℝ)

theorem geometric_sum (B : ℝ) : Summable (fun n : ℕ => (1/2 : ℝ) ^ n * B) :=
  (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_right _

theorem real_expansion (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (hf : Continuous F) :
    HasSum (term ν X F) (pairing ν X (fun σ => Real.exp (F σ))) := by
  let g (r : ℕ) (σ) := X σ * F σ ^ r / (r.factorial : ℝ)
  have hi (r) : Integrable (g r) ν.toMeasure :=
    ((hX.mul (.of_continuous (hf.pow r))).integrable ν).div_const _
  have hg (σ) : (∑' r, g r σ) = X σ * Real.exp (F σ) := by
    simp only [g, mul_div_assoc]
    rw [tsum_mul_left, Real.exp_eq_exp_ℝ]
    exact congrArg (X σ * ·) (NormedSpace.expSeries_div_hasSum_exp (F σ)).tsum_eq
  have hs : Summable (fun r => ∫ σ, ‖g r σ‖ ∂ν.toMeasure) := by
    refine .of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun r => ?_) (geometric_sum (∫ σ, |X σ| * Real.exp (2 * |F σ|) ∂ν.toMeasure))
    rw [← integral_const_mul]
    refine integral_mono (hi r).norm ((Report.integrable_pressure ν hX hf).const_mul _) ?_
    intro σ
    simp only [g, Real.norm_eq_abs, abs_div, Nat.abs_cast, abs_mul, abs_pow,
      mul_div_assoc, mul_left_comm _ |X σ|]
    exact mul_le_mul_of_nonneg_left (Report.term_bound _ _) (abs_nonneg _)
  have he := hasSum_integral_of_summable_integral_norm hi hs
  simp_rw [hg] at he
  simpa only [term, pairing, g, integral_div] using! he

theorem Dominated.term_bound (h : Dominated ν s X C) (hc : 0 ≤ C)
    (hf : Continuous F) (hs : DependsOn F (Report.window 128 s : Set Site)) (r : ℕ) :
    ‖term ν X F r‖ ≤ (1/2:ℝ)^r *
      (C * ∫ σ, Real.exp (2 * |F σ|) ∂(localLaw s).toMeasure) := by
  have hb : IsBoundedObservable (fun σ => F σ ^ r) := .of_continuous (hf.pow r)
  have hg : IsBoundedObservable (fun σ => Real.exp (2 * |F σ|)) :=
    .of_continuous (continuous_const.mul hf.abs).rexp
  have hm := h _ hb (fun _ _ e => congrArg (· ^ r) (hs e))
  rw [term, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  refine (div_le_div_of_nonneg_right hm (Nat.cast_nonneg _)).trans ?_
  rw [mul_div_assoc, mul_left_comm _ C]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [← integral_div, ← integral_const_mul]
  refine integral_mono (((hb.integrable _).abs).div_const _)
    ((hg.integrable _).const_mul _) (fun σ => ?_)
  rw [abs_pow]
  exact Report.term_bound _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
