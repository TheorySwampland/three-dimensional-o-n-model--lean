module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Tilt
import Mathlib.Tactic.Ring

/-! Neutrality in os/contraction.md, lines 142–166. Expanding one source
and applying the selection rule to the other leaves only equal powers.
Thus the integral depends on the two coefficients through their product. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Three

open Filter MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Charge
open scoped ComplexConjugate

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {turn : Circle → Ω → Ω} {W : Ω → ℝ} {P : Ω → ℂ}

private theorem weighted_expansion {X Y : Ω → ℂ} (hX : Continuous X) (hY : Continuous Y) :
    HasSum (fun n : ℕ => (∫ ω, X ω * Y ω ^ n ∂μ) / (n.factorial : ℂ))
      (∫ ω, X ω * Complex.exp (Y ω) ∂μ) := by
  let b (n : ℕ) (ω : Ω) := ‖X ω‖ * (‖Y ω‖^n / (n.factorial : ℝ))
  have hb (ω : Ω) : HasSum (fun n => b n ω) (‖X ω‖ * Real.exp ‖Y ω‖) :=
    (exp_series _).mul_left _
  simp_rw [← integral_div, mul_div_assoc]
  refine hasSum_integral_of_dominated_convergence b
    (fun n => (hX.mul ((hY.pow n).div_const _)).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun ω => ?_)
    (Eventually.of_forall fun ω => (hb ω).summable) ?_
    (Eventually.of_forall fun ω => (AngularCharge.cexp_series _).mul_left _)
  · simp only [b, norm_mul, norm_div, norm_pow, Complex.norm_natCast, le_refl]
  · simp_rw [fun ω => (hb ω).tsum_eq]
    exact (hX.norm.mul hY.norm.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem neutral_expansion (h : Multi.Rotating μ turn W P P) (a b : ℂ) :
    HasSum (fun n : ℕ =>
      ((∫ ω, (W ω : ℂ) * ((a*b) * (P ω * conj (P ω)))^n ∂μ) /
        (n.factorial : ℂ)) / (n.factorial : ℂ))
      (∫ ω, (W ω : ℂ) * Complex.exp (a * P ω + b * conj (P ω)) ∂μ) := by
  have hw := Complex.continuous_ofReal.comp h.weight
  have hx : Continuous (fun ω => a * P ω) := continuous_const.mul h.first
  have hy : Continuous (fun ω => b * conj (P ω)) := continuous_const.mul h.second.star
  have he (ω) : (W ω : ℂ) * Complex.exp (a * P ω + b * conj (P ω)) =
      (W ω : ℂ) * Complex.exp (b * conj (P ω)) * Complex.exp (a * P ω) := by
    rw [Complex.exp_add, mul_comm (Complex.exp (a * P ω)), mul_assoc]
  simp_rw [he]
  refine (weighted_expansion (μ := μ)
    (X := fun ω => (W ω : ℂ) * Complex.exp (b * conj (P ω))) (hw.mul hy.cexp) hx).congr_fun
    fun n => ?_
  have hs := Multi.integral_selected n h.preserving
    (X := fun ω => (W ω : ℂ) * (a * P ω)^n) (Y := fun ω => b * conj (P ω))
    (hw.mul (hx.pow n)) hy
    (fun z ω => by rw [h.invariant, h.positive, mul_left_comm a, mul_pow, mul_left_comm])
    (fun z ω => by rw [h.negative, map_mul, mul_left_comm])
  have h₁ (ω) : (W ω : ℂ) * Complex.exp (b * conj (P ω)) * (a * P ω)^n =
      (W ω : ℂ) * (a * P ω)^n * Complex.exp (b * conj (P ω)) := mul_right_comm _ _ _
  have h₂ (ω) : (W ω : ℂ) * (a * P ω)^n * (b * conj (P ω))^n =
      (W ω : ℂ) * ((a*b) * (P ω * conj (P ω)))^n := by
    rw [mul_assoc, ← mul_pow, mul_mul_mul_comm]
  simp_rw [h₁, hs, h₂]

theorem tilt_balanced (h : Multi.Rotating μ turn W P P) {t : ℝ} (ht : 0 ≤ t) :
    Multi.tilt μ W P P t = ∫ ω, W ω * Real.exp (2 * Real.sqrt t * (P ω).re) ∂μ := by
  have h₁ := neutral_expansion h t 1
  have h₂ := neutral_expansion h (Real.sqrt t) (Real.sqrt t)
  simp only [mul_one, one_mul] at h₁
  simp only [← Complex.ofReal_mul, Real.mul_self_sqrt ht] at h₂
  have he (ω) : (Real.sqrt t : ℂ) * P ω + (Real.sqrt t : ℂ) * conj (P ω) =
      ((2 * Real.sqrt t * (P ω).re : ℝ) : ℂ) := by
    rw [← mul_add, Complex.add_conj, ← Complex.ofReal_mul]
    congr 1
    ring
  rw [Multi.tilt, h₁.unique h₂]
  simp only [he, ← Complex.ofReal_exp, ← Complex.ofReal_mul, integral_complex_ofReal,
    Complex.ofReal_re]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Three
end
