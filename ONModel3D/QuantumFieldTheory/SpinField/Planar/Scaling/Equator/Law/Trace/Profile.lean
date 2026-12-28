module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Convex
public import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Topology

/-! The spectral data used on one orbit in the trace argument.
The convexity test is imposed on the smoothed reading only.
Positivity transfers a zero of the average to an actual translate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace

open Filter MeasureTheory Set
open scoped Topology

def reading (σ : ℝ → Measure ℝ) (w : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x, w x ∂σ s

/-- The normalized spectrum, a dominating measure, one spectral
window, and a finite nonzero positive measure for averaging in time. -/
structure Profile (v : ℝ → ℝ) where
  σ : ℝ → Measure ℝ
  ρ : Measure ℝ
  w : ℝ → ℝ
  κ : Measure ℝ
  finite : IsFiniteMeasure κ
  nonzero : NeZero κ
  dominated : ∀ s, σ s ≤ ρ
  window : Integrable w ρ
  nonneg : 0 ≤ w
  positive : ∀ᵐ x ∂ρ, 0 < w x
  exponential : ∀ s, Integrable (fun x => Real.exp (-x)) (σ s)
  value : ∀ s, laplace (σ s) = v s
  measurable : Measurable (reading σ w)
  convex : ConvexOn ℝ univ (average κ (reading σ w))

/-- For an analytic nonzero Fourier transform and a diffuse majorant,
the isolated zeros of the window have zero spectral mass. -/
theorem analytic_window_pos {ρ : Measure ℝ} [NullSingletonClass ρ] {g : ℝ → ℂ}
    (hg : AnalyticOnNhd ℝ g univ) {x : ℝ} (hx : g x ≠ 0) :
    ∀ᵐ u ∂ρ, 0 < ‖g u‖ ^ 2 := by
  have he : g ⁻¹' {0}ᶜ ∈ ae (ρ.restrict univ) :=
    ae_restrict_le_codiscreteWithin MeasurableSet.univ
      (hg.preimage_zero_mem_codiscreteWithin hx (mem_univ _) isConnected_univ)
  rw [Measure.restrict_univ] at he
  filter_upwards [he] with u hu
  exact sq_pos_of_pos (norm_pos_iff.mpr hu)

theorem Profile.exists_zero {v : ℝ → ℝ} (h : Profile v)
    {s : ℕ → ℝ} (hv : ∀ u, Tendsto (fun j => v (s j + u)) atTop (𝓝 0)) :
    ∃ t, v t = 0 := by
  have := h.finite
  have := h.nonzero
  have hb (t : ℝ) : reading h.σ h.w t ≤ ∫ x, h.w x ∂h.ρ :=
    integral_mono_measure (h.dominated t) (Eventually.of_forall h.nonneg) h.window
  have hn : 0 ≤ reading h.σ h.w := fun _ => integral_nonneg h.nonneg
  have ht (u : ℝ) : Tendsto (fun j => reading h.σ h.w (s j + u)) atTop (𝓝 0) := by
    refine window_tendsto h.nonneg h.window (μ := fun j => h.σ (s j + u))
      (fun _ => h.dominated _) (fun _ => h.exponential _) ?_
    exact (hv u).congr fun _ => (h.value _).symm
  obtain ⟨t, hz⟩ := Trace.exists_zero h.measurable hn hb h.convex ht
  exact ⟨t, (h.value t).symm.trans
    (laplace_zero h.nonneg h.window h.positive (h.dominated t) hz)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace
end
