module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Average

/-!
# Recovering a small exponential moment

The first moment controls the loss in reducing the exponential
parameter by a factor two. The estimate is uniform over all parent
radii and reference laws.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open scoped Topology

variable {r m n p : ℕ} {o x y : Site} {s : ℕ → ℝ} {β C : ℝ}
variable {F : Reading} {k : ℕ} {t L : ℝ}

theorem exp_cost (L : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    2 * L * Real.exp u ≤ 2*L + Real.exp (2*u) + L^2 * u := by
  have hp := Real.exp_pos u
  have h₀ : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp hu)
  have h₁ : Real.exp u - 1 ≤ u * Real.exp u := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) hp.le
    rw [Real.exp_neg,inv_mul_cancel₀ hp.ne'] at h
    linarith only [h]
  have h₂ := mul_nonneg (sq_nonneg (L - Real.exp u)) h₀
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg L)
  rw [two_mul u,Real.exp_add]
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₂,h₃,sq_nonneg (Real.exp u)]

theorem reduce {X : SpinConfiguration 2 → ℝ} {μ : Law} (hc : Continuous X)
    (hp : ∀ σ, 0 ≤ X σ) (hL : 0 < L) (ht : 0 < t) (ht' : L*t*C ≤ 1)
    (hm : (∫ σ, X σ ∂μ.toMeasure) ≤ C)
    (hd : (∫ σ, Real.exp (2*t * X σ) ∂μ.toMeasure) ≤ L) :
    (∫ σ, Real.exp (t * X σ) ∂μ.toMeasure) ≤ 2 := by
  have h₁ : Integrable (fun σ => Real.exp (t * X σ)) μ.toMeasure :=
    integrable μ (continuous_const.mul hc).rexp
  have h₂ : Integrable (fun σ => Real.exp (2*t * X σ)) μ.toMeasure :=
    integrable μ (continuous_const.mul hc).rexp
  have h₃ := (integrable μ hc).const_mul (L^2*t)
  have hu : ∀ σ, 2 * L * Real.exp (t * X σ) ≤
      (2*L + Real.exp (2*t * X σ)) + L^2*t * X σ := by
    intro σ
    rw [mul_assoc (2:ℝ) t,mul_assoc (L^2) t]
    exact exp_cost _ (mul_nonneg ht.le (hp σ))
  have hi := integral_mono (h₁.const_mul (2*L))
    (((integrable_const (2*L)).add h₂).add h₃) hu
  rw [integral_const_mul,integral_add' ((integrable_const (2*L)).add h₂) h₃,
    integral_add' (integrable_const (2*L)) h₂,integral_const,probReal_univ,one_smul,
    integral_const_mul] at hi
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*L)
  linarith only [hi,hd,mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ L^2*t),
    mul_le_mul_of_nonneg_left ht' hL.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial
end
