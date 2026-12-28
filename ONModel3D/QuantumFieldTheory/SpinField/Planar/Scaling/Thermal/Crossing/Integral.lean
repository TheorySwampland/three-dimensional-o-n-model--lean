module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Mode
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation under the radial integrals. An exponential moment
of each channel suffices. No common radius or density is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open MeasureTheory Filter
open scoped Topology

theorem Axis.along (i : Axis) (z : ℝ × ℝ) :
    Tendsto (fun t => z + i.step t) (𝓝 0) (𝓝 z) := by
  simpa only [Axis.step_zero, add_zero] using (continuous_const.fun_add i.continuous).tendsto
    (0 : ℝ) (f := fun t => z + i.step t)

namespace Spectrum

/-- Convergence of the radial integral at a larger radius than the
self-dual point. The measure already includes the decay at that point. -/
def Room (ν : Spectrum) : Prop :=
  ∀ g, ∃ ε > (0 : ℝ), Integrable (fun x => Real.exp (ε * x.1)) (ν g)

/-- Differentiate the radial modes, integrate, and restore the vacuum. -/
def amplitude (ν : Spectrum) (Δ : ℝ) (d : ℕ × ℕ) (z : ℝ × ℝ) (g : Sector) : ℝ :=
  (if g = .singlet then mixed Δ d z (0, 0) else 0) +
    ∫ x, mixed Δ d z x ∂ν g

variable {ν : Spectrum}

theorem Supported.spin (hs : Supported ν) (g : Sector) :
    ∀ᵐ x ∂ν g, (x.2 : ℝ) ≤ x.1 :=
  (hs g).mono fun _ h => (le_add_of_nonneg_right zero_le_one).trans h.2

theorem Room.integrable (h : Room ν) (hs : Supported ν) (Δ : ℝ) (d : ℕ × ℕ) (g : Sector) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), Integrable (mixed Δ d z) (ν g) := by
  obtain ⟨ε, hε, hi⟩ := h g
  obtain ⟨C, _, hc⟩ := mixed_bound Δ d hε
  exact hc.mono fun z hz => (hi.const_mul C).mono' (mixed_measurable Δ d z).aestronglyMeasurable
    ((hs.spin g).mono fun x hx => hz x hx)

theorem Room.mode_integrable (h : Room ν) (hs : Supported ν) (Δ : ℝ) (a b : ℕ)
    (hn : a + b ≤ 11) (g : Sector) : Integrable (mode Δ a b) (ν g) := by
  have hmode : mode Δ a b = fun x => 2 ^ (11 - (a + b)) * mixed Δ (a, b) 0 x :=
    funext (mode_eq_mixed Δ a b hn)
  rw [hmode]
  exact (h.integrable hs Δ (a, b) g).self_of_nhds.const_mul _

private theorem integral_step (h : Room ν) (hs : Supported ν)
    (Δ : ℝ) (d : ℕ × ℕ) (i : Axis) (g : Sector) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      HasDerivAt (fun t => ∫ x, mixed Δ d (z + i.step t) x ∂ν g)
        (∫ x, mixed Δ (i.raise d) z x ∂ν g) 0 := by
  obtain ⟨ε, hε, hi⟩ := h g
  obtain ⟨C, _, hc⟩ := mixed_bound Δ (i.raise d) hε
  filter_upwards [h.integrable hs Δ d g, hc.eventually_nhds] with z hz hc'
  let s := {t : ℝ | ∀ x : ℝ × ℕ, (x.2 : ℝ) ≤ x.1 →
    ‖mixed Δ (i.raise d) (z + i.step t) x‖ ≤ C * Real.exp (ε * x.1)}
  have hmem : s ∈ 𝓝 (0 : ℝ) := (i.along z).eventually hc'
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν g)
    (F := fun t => mixed Δ d (z + i.step t))
    (F' := fun t => mixed Δ (i.raise d) (z + i.step t))
    (bound := fun x => C * Real.exp (ε * x.1)) hmem
    (Eventually.of_forall fun _ => (mixed_measurable _ _ _).aestronglyMeasurable)
    (by simpa only [Axis.step_zero, add_zero] using hz)
    (mixed_measurable _ _ _).aestronglyMeasurable
    ((hs.spin g).mono fun x hx t ht => ht x hx) (hi.const_mul C)
    (Eventually.of_forall fun x t _ => mixed_deriv Δ d i z x t)
  simpa only [Axis.step_zero, add_zero] using hd.2

/-- The integral of the differentiated modes is the partial derivative
of the full four-point amplitude, for every derivative order. -/
theorem Room.amplitude_deriv (h : Room ν) (hs : Supported ν) (Δ : ℝ)
    (d : ℕ × ℕ) (i : Axis) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ∀ g, HasDerivAt
      (fun t => amplitude ν Δ d (z + i.step t) g) (amplitude ν Δ (i.raise d) z g) 0 := by
  filter_upwards [integral_step h hs Δ d i .singlet, integral_step h hs Δ d i .odd,
    integral_step h hs Δ d i .charged] with z hS hA hT
  have hv := mixed_deriv Δ d i z (0, 0) 0
  rw [Axis.step_zero, add_zero] at hv
  intro g
  cases g
  · simpa only [amplitude, ite_true] using! hv.add hS
  · simpa only [amplitude, reduceCtorEq, ite_false, zero_add] using hA
  · simpa only [amplitude, reduceCtorEq, ite_false, zero_add] using hT

theorem reading_eq_amplitude (ν : Spectrum) (Δ : ℝ) {a b : ℕ} (hn : a + b ≤ 11) (g : Sector) :
    reading ν Δ a b g = 2 ^ (11 - (a + b)) * amplitude ν Δ (a, b) 0 g := by
  unfold reading amplitude
  simp only [mode_eq_mixed Δ a b hn, integral_const_mul, mul_add]
  split <;> simp

end Spectrum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
