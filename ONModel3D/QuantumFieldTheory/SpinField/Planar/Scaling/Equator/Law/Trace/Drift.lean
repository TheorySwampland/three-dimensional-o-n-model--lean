module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Weight
import Mathlib.Analysis.Convex.Deriv

/-! Convexity of a smoothed trace window follows from a compensated
jump inequality. The averaging measure is explicit, and the total jump
intensity and first absolute moment may both be infinite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace

open Filter MeasureTheory Set

variable {F F₁ F₂ : ℝ → ℝ} {ξ : Measure ℝ}

/-- An ordinary absolutely convergent integral represents the second
derivative of the smoothed window. -/
theorem compensated (hi : Integrable (fun v => v ^ 2) ξ)
    (h₀ : ∀ s, HasDerivAt F (F₁ s) s) (h₁ : ∀ s, HasDerivAt F₁ (F₂ s) s)
    (hc : Continuous F₂) {B : ℝ} (hb : ∀ x, ‖F₂ x‖ ≤ B) (s : ℝ) :
    Integrable (fun v => F (s + v) - F s - v * F₁ s) ξ ∧
    average (triangle ξ) F₂ s = ∫ v, F (s + v) - F s - v * F₁ s ∂ξ := by
  simpa only [remainder h₀ h₁ hc] using triangle_formula hi hc hb s

/-- The drift has been removed inside the integral. No principal value
is used in deducing convexity. -/
theorem average_convex (hi : Integrable (fun v => v ^ 2) ξ)
    (h₀ : ∀ s, HasDerivAt F (F₁ s) s) (h₁ : ∀ s, HasDerivAt F₁ (F₂ s) s)
    (hc : Continuous F₂) {B₀ B₁ B₂ : ℝ}
    (hb₀ : ∀ x, ‖F x‖ ≤ B₀) (hb₁ : ∀ x, ‖F₁ x‖ ≤ B₁) (hb₂ : ∀ x, ‖F₂ x‖ ≤ B₂)
    (hd : ∀ s, 0 ≤ ∫ v, F (s + v) - F s - v * F₁ s ∂ξ) :
    ConvexOn ℝ univ (average (triangle ξ) F) := by
  have := triangle_finite hi
  have hc₁ : Continuous F₁ := continuous_iff_continuousAt.mpr fun s => (h₁ s).continuousAt
  have d₀ := average_deriv (κ := triangle ξ) h₀ hc₁ hb₀ hb₁
  have d₁ := average_deriv (κ := triangle ξ) h₁ hc hb₁ hb₂
  have he : deriv (average (triangle ξ) F) = average (triangle ξ) F₁ :=
    funext fun s => (d₀ s).deriv
  apply convexOn_univ_of_deriv2_nonneg fun s => (d₀ s).differentiableAt
  · rw [he]
    exact fun s => (d₁ s).differentiableAt
  · intro s
    change 0 ≤ deriv (deriv (average (triangle ξ) F)) s
    rw [he, (d₁ s).deriv, (compensated hi h₀ h₁ hc hb₂ s).2]
    exact hd s

/-- Build the trace criterion from the single window jump inequality.
The spectral majorant supplies the bound on the window itself. -/
def Profile.of_compensated {v w : ℝ → ℝ} {σ : ℝ → Measure ℝ} {ρ : Measure ℝ}
    (hσ : ∀ s, σ s ≤ ρ) (hw : Integrable w ρ) (hn : 0 ≤ w)
    (hp : ∀ᵐ x ∂ρ, 0 < w x) (he : ∀ s, Integrable (fun x => Real.exp (-x)) (σ s))
    (hv : ∀ s, laplace (σ s) = v s)
    (hi : Integrable (fun u => u ^ 2) ξ) (hξ : 0 < ∫ u, u ^ 2 ∂ξ)
    (h₀ : ∀ s, HasDerivAt (reading σ w) (F₁ s) s) (h₁ : ∀ s, HasDerivAt F₁ (F₂ s) s)
    (hc : Continuous F₂) {B₁ B₂ : ℝ}
    (hb₁ : ∀ x, ‖F₁ x‖ ≤ B₁) (hb₂ : ∀ x, ‖F₂ x‖ ≤ B₂)
    (hd : ∀ s, 0 ≤ ∫ u, reading σ w (s + u) - reading σ w s - u * F₁ s ∂ξ) :
    Profile v where
  σ := σ
  ρ := ρ
  w := w
  κ := triangle ξ
  finite := triangle_finite hi
  nonzero := triangle_nonzero hi hξ
  dominated := hσ
  window := hw
  nonneg := hn
  positive := hp
  exponential := he
  value := hv
  measurable := (continuous_iff_continuousAt.mpr fun s => (h₀ s).continuousAt).measurable
  convex := by
    refine average_convex hi h₀ h₁ hc (B₀ := ∫ x, w x ∂ρ) ?_ hb₁ hb₂ hd
    intro s
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ reading σ w s from integral_nonneg hn)]
    exact integral_mono_measure (hσ s) (.of_forall hn) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace
end
