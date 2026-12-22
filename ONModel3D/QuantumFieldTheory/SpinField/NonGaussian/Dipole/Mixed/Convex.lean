module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Mixed.Moment
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cauchy–Schwarz under the squared charge-two observable. A bound on
the ratio at order three descends to order one without division by a
possibly zero moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Mixed

open MeasureTheory StatisticalMechanics.PhaseDiagram
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (D E : Finset Site)

theorem power_nonneg (n : ℕ) : 0 ≤ power ν D E n := by
  rw [power_eq]
  exact integral_nonneg fun _ => mul_nonneg (pow_nonneg (sq_nonneg _) _) (sq_nonneg _)

private theorem integral_cs (A B : SpinConfiguration 2 → ℝ) (ha : Continuous A)
    (hb : Continuous B) :
    (∫ σ, A σ * B σ ∂ν.toMeasure)^2 ≤
      (∫ σ, A σ ^ 2 ∂ν.toMeasure) * ∫ σ, B σ ^ 2 ∂ν.toMeasure := by
  have hc (F : SpinConfiguration 2 → ℝ) (hf : Continuous F) :
      Integrable (fun σ => F σ ^ 2) ν.toMeasure :=
    (hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := abs_integral_mul_le_sqrt (f := A) (g := B) (hc _ ha) (hc _ hb)
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h'

theorem power_logConvex (n : ℕ) :
    (power ν D E (n+1))^2 ≤ power ν D E n * power ν D E (n+2) := by
  let M := signal D XY.evaluation
  let Q := signal E (fun x => XY.evaluation x ^ 2)
  let A (k : ℕ) (σ : SpinConfiguration 2) := M σ ^ k * Q σ
  have hc (k) : Continuous (A k) :=
    ((continuous_signal D XY.evaluation).pow k).mul (continuous_signal E _)
  have he (k) : power ν D E k = ∫ σ, A k σ ^ 2 ∂ν.toMeasure := by
    rw [power_eq]
    apply integral_congr_ae
    filter_upwards with σ
    change (M σ ^ 2)^k * Q σ ^ 2 = (M σ ^ k * Q σ)^2
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2]
  have he' : power ν D E (n+1) = ∫ σ, A n σ * A (n+2) σ ∂ν.toMeasure := by
    rw [he]
    apply integral_congr_ae
    filter_upwards with σ
    simp only [A, pow_add, pow_one]
    ring
  rw [he', he, he]
  exact integral_cs ν _ _ (hc _) (hc _)

private theorem descend {x y z C : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ C)
    (h : y^2 ≤ x * z) (hz : z ≤ C * y) : y ≤ C * x := by
  rcases le_or_gt y 0 with hy | hy
  · exact hy.trans (mul_nonneg hc hx)
  apply le_of_mul_le_mul_right _ hy
  rw [← sq]
  exact h.trans ((mul_le_mul_of_nonneg_left hz hx).trans_eq (by ring))

theorem power_one_le {C : ℝ} (hc : 0 ≤ C) (h : power ν D E 3 ≤ C * power ν D E 2) :
    power ν D E 1 ≤ C * power ν D E 0 :=
  descend (power_nonneg ν D E 0) hc (power_logConvex ν D E 0)
    (descend (power_nonneg ν D E 1) hc (power_logConvex ν D E 1) h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Mixed
end
