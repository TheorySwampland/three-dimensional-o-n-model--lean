module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Transport

/-! Bound the late-time average over both labels directly from
the fixed-angle envelope. This step precedes the pulse comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

variable {M : ℝ → ℝ → ℝ → ℝ} {B p b A z : ℝ}

theorem Growth.fixed (h : Growth M B) (hp : 0 < p) (hb : b ∈ Ioc 0 B) (A : ℝ) :
    ∃ C : ℝ, ∀ᶠ t in atTop, ∀ x y : ℝ, |x| ≤ A → |y| ≤ A →
      |mixture M (law p) b (t + x) (t + y)| ≤ C := by
  obtain ⟨g, hg, hd⟩ := h.window hp hb A
  refine ⟨∫ z, g z ∂law p, ?_⟩
  filter_upwards [hd] with t ht x y hx hy
  rw [mixture, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hg ((ht x y hx hy).2.mono fun r hr => by
    rwa [Real.norm_eq_abs])

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x y : Ω → ℝ} {T : ℕ → ℝ → ℝ}

/-- The fixed-aperture input to the pulse comparison. No pre-existing
limit of any angular table enters this estimate. -/
theorem Growth.local_bound (h : Growth M B) (hp : 0 < p) (hz : Real.exp z ≤ B)
    (ha : LabelAverage (mixture M (law p) ∘ opening z) T μ x y A) : Local T := by
  refine Eventually.frequently ?_
  filter_upwards [ha.average] with k hk
  obtain ⟨C, hc⟩ := h.fixed hp ((opening_valid hz).valid k) A
  refine ⟨C, ?_⟩
  filter_upwards [hk, hc] with t ht hbound
  rw [ht.2, ← Real.norm_eq_abs]
  have hh := norm_integral_le_of_norm_le (integrable_const (μ := μ) C)
    (f := fun r => (mixture M (law p) ∘ opening z) k (t + x r) (t + y r))
    (ha.support.mono fun r hr => by
      rw [Real.norm_eq_abs]
      exact hbound _ _ hr.1 hr.2)
  simpa only [integral_const, probReal_univ, one_smul] using hh

theorem Growth.diagonal (h : Growth M B) (hb : b ∈ Ioc 0 B) :
    ∃ D : ℝ, ∀ᶠ s in atTop, M b s s ≤ D := by
  obtain ⟨C, _, d, ⟨D, hd⟩, he⟩ := h 0 le_rfl
  refine ⟨C * (1 + |Real.log b|) + D, ?_⟩
  filter_upwards [hd] with s hs
  have hh := he b hb s s (by simp)
  rw [max_self] at hh
  exact (le_abs_self _).trans (hh.trans (add_le_add le_rfl hs))

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
