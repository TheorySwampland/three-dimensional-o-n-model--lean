module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The same vacuum pole occurs in the curved and flat radial readings.
Their difference is controlled before letting the cutoff vanish. This
gives the large-source power without differentiating a remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum

open Filter Real Set MeasureTheory
open scoped Topology

def planar (g : ℝ → ℝ) (U ε : ℝ) : ℝ :=
  (∫ r in Ioi ε, flat g r) + π * U ^ 2 / ε

def stereographic (L : ℝ) (f : ℝ → ℝ) (U ε : ℝ) : ℝ :=
  (∫ r in Ioi ε, curved L f r) + L * (π * U ^ 2 / ε)

variable {U L c v : ℝ} {f g : ℝ → ℝ}

theorem Plane.finite (h : Plane f g) (hL : 0 < L)
    (hc : Tendsto (planar g U) (𝓝[>] 0) (𝓝 c))
    (hv : Tendsto (stereographic L f U) (𝓝[>] 0) (𝓝 v)) :
    |v - L * c| ≤ π / 4 * ((∫ r in Ioi (0 : ℝ), sixth f r) / L) +
      π * (L * ∫ r in Ioi (0 : ℝ), fourth f g r) := by
  refine le_of_tendsto (hv.sub (hc.const_mul L)).abs ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  dsimp only [stereographic, planar]
  rw [mul_add, add_sub_add_right_eq_sub]
  exact (h.integral_error hL hε).trans_eq (by ring)

/-- With `L = T^(1/d)` these are the two small remainders needed at
strong source. The far-chart contribution `e` is already in the units
of the spherical pairing. -/
theorem strong_source {F : ℝ → ℝ → ℝ} {I e l : ℝ → ℝ}
    (hl : ∀ᶠ T in atTop, 0 < l T)
    (hc : Tendsto (planar g U) (𝓝[>] 0) (𝓝 c))
    (h : ∀ᶠ T in atTop, Plane (F T) g ∧
      Tendsto (stereographic (l T) (F T) U) (𝓝[>] 0) (𝓝 (I T - e T)))
    (he : Tendsto e atTop (𝓝 0))
    (h₁ : Tendsto (fun T => (∫ r in Ioi (0 : ℝ), sixth (F T) r) / l T) atTop (𝓝 0))
    (h₂ : Tendsto (fun T => l T * ∫ r in Ioi (0 : ℝ), fourth (F T) g r) atTop (𝓝 0)) :
    Tendsto (fun T => I T - c * l T) atTop (𝓝 0) := by
  have hb := (h₁.const_mul (π / 4)).add (h₂.const_mul π)
  rw [mul_zero, mul_zero, add_zero] at hb
  have hv : Tendsto (fun T => I T - e T - l T * c) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [hl, h] with T hL ht using ht.1.finite hL hc ht.2
  have ht := hv.add he
  rw [add_zero] at ht
  exact ht.congr fun T => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum
