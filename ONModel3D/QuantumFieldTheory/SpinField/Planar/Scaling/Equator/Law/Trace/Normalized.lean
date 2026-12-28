module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Drift
import Mathlib.MeasureTheory.Topology

/-! A single unscaled spectral measure and an analytic nonnegative
Schwartz window furnish the trace profile for an entire orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace

open Filter MeasureTheory Set
open scoped NNReal SchwartzMap

variable {σ ξ : Measure ℝ} {v : ℝ → ℝ} {C : ℝ≥0} {w : 𝓢(ℝ, ℝ)}

theorem laplace_rescale
    (hv : ∀ r : ℝ, 0 < r → (∫ x, Real.exp (-(r * x)) ∂σ) = (r ^ 6)⁻¹ * v (Real.log r))
    (s : ℝ) : laplace (rescale σ s) = v s := by
  have he : Real.exp (6 * s) = Real.exp s ^ 6 := by simpa using Real.exp_natCast_mul 6 s
  unfold laplace rescale
  rw [integral_smul_measure, integral_map (by fun_prop) (by fun_prop), hv _ (Real.exp_pos _),
    ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, Real.log_exp, he,
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem positive_window (C : ℝ≥0) (ha : AnalyticOnNhd ℝ w univ) (hn : ∀ x, 0 ≤ w x)
    (hw : w ≠ 0) : ∀ᵐ x ∂quintic C, 0 < w x := by
  obtain ⟨x, hx⟩ : ∃ x, w x ≠ 0 := by
    by_contra! h
    exact hw (SchwartzMap.ext h)
  have he : w ⁻¹' {0}ᶜ ∈ ae ((quintic C).restrict univ) :=
    ae_restrict_le_codiscreteWithin MeasurableSet.univ
      (ha.preimage_zero_mem_codiscreteWithin hx (mem_univ _) isConnected_univ)
  rw [Measure.restrict_univ] at he
  filter_upwards [he] with y hy
  exact (hn y).lt_of_ne (Ne.symm hy)

/-- The nonlocal comparison for this one window. Both readings use
the same spectral measure, prior to applying the specified rescaling. -/
def Comparison (σ ξ : Measure ℝ) (w : 𝓢(ℝ, ℝ)) : Prop :=
  ∀ s, 0 ≤ ∫ u, reading (rescale σ) w (s + u) - reading (rescale σ) w s -
    u * reading (rescale σ) (generator w) s ∂ξ

def Profile.of_quintic (h : σ ≤ quintic C)
    (hv : ∀ r : ℝ, 0 < r → (∫ x, Real.exp (-(r * x)) ∂σ) = (r ^ 6)⁻¹ * v (Real.log r))
    (ha : AnalyticOnNhd ℝ w univ) (hn : ∀ x, 0 ≤ w x) (hw : w ≠ 0)
    (hi : Integrable (fun u => u ^ 2) ξ) (hξ : 0 < ∫ u, u ^ 2 ∂ξ)
    (hd : Comparison σ ξ w) : Profile v :=
  .of_compensated (rescale_le h) (quintic_integrable C w) hn (positive_window C ha hn hw)
    (fun s => (quintic_laplace C).mono_measure (rescale_le h s))
    (laplace_rescale hv) hi hξ (reading_deriv h w) (reading_deriv h (generator w))
    (reading_continuous h _) (reading_bound h _) (reading_bound h _) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace
end
