module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Geometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite-aperture bound for the same-sign force. The signed radius
separation can vanish and the comparison still holds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Slide

variable {F g : ℝ → ℝ → ℝ} {B u b d x y t : ℝ} {a : ℕ}

/-- Difference of the two adjacent radial integrals between actual
moving endpoints. The orientation of the interval is retained. -/
def change (g : ℝ → ℝ → ℝ) (t x y u : ℝ) :=
  ∫ s in x..y, g u (t + s) - g (2 * u) (t + s)

/-- The averaged force times the signed separation is the radial
secant, with one common disk term at all angles. -/
structure Secant (F g : ℝ → ℝ → ℝ) (B t x y d : ℝ) : Prop where
  force : Ordered F B
  order : ∀ s, AntitoneOn (fun v => g v s) (Ioc 0 B)
  integrable : ∀ v ∈ Ioc 0 B, ∀ a, IntegrableOn (fun s => g v (t + s)) (band a)
  identity : ∃ D : ℝ, ∀ v ∈ Ioc 0 B,
    2 * d * mean F v = D - ∫ s in x..y, g v (t + s)

theorem change_le (ho : ∀ s, AntitoneOn (fun v => g v s) (Ioc 0 B))
    (hi : ∀ v ∈ Ioc 0 B, IntegrableOn (fun s => g v (t + s)) (band a))
    (hx : x ∈ band a) (hy : y ∈ band a) (hu : 0 < u) (hB : 2 * u ≤ B) :
    |change g t x y u| ≤ jump g a u t := by
  have hm : uIoc x y ⊆ band a := uIoc_subset_uIcc.trans (uIcc_subset_Icc hx hy)
  have h₁ : u ∈ Ioc 0 B := ⟨hu, by linarith only [hu, hB]⟩
  have h₂ : 2 * u ∈ Ioc 0 B := ⟨mul_pos zero_lt_two hu, hB⟩
  have hp (s : ℝ) : 0 ≤ g u (t + s) - g (2 * u) (t + s) :=
    sub_nonneg.mpr (ho _ h₁ h₂ (by linarith only [hu]))
  unfold change jump
  rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc, abs_of_nonneg (integral_nonneg hp)]
  exact (setIntegral_mono_set ((hi u h₁).sub (hi _ h₂)) (.of_forall hp) hm.eventuallySubset).trans
    (le_abs_self _)

namespace Secant

variable (h : Secant F g B t x y d)

include h in
theorem adjacent (hx : x ∈ band a) (hy : y ∈ band a) (hu : 0 < u) (hB : 2 * u ≤ B) :
    2 * d * (mean F (2 * u) - mean F u) = change g t x y u := by
  obtain ⟨D, hd⟩ := h.identity
  have h₁ : u ∈ Ioc 0 B := ⟨hu, by linarith only [hu, hB]⟩
  have h₂ : 2 * u ∈ Ioc 0 B := ⟨mul_pos zero_lt_two hu, hB⟩
  have hm : uIoc x y ⊆ band a := uIoc_subset_uIcc.trans (uIcc_subset_Icc hx hy)
  have hi (v : ℝ) (hv : v ∈ Ioc 0 B) :
      IntervalIntegrable (fun s => g v (t + s)) volume x y :=
    intervalIntegrable_iff.mpr ((h.integrable _ hv a).mono_set hm)
  rw [change, intervalIntegral.integral_sub (hi u h₁) (hi _ h₂)]
  linarith only [hd _ h₁, hd _ h₂]

include h in
/-- Exactly two adjacent jumps suffice for the force error, uniformly
over arbitrary ordered or reversed endpoints in the compact window. -/
theorem force_error (hx : x ∈ band a) (hy : y ∈ band a) (hb : 0 < b) (hB : 4 * b ≤ B) :
    |d * (F b b - mean F b)| ≤ jump g a b t + jump g a (2 * b) t := by
  have h₁ : 2 * b ≤ B := by linarith only [hb, hB]
  have h₂ : 2 * (2 * b) ≤ B := by linarith only [hB]
  have hp := mul_pos zero_lt_two hb
  have e₁ := h.adjacent hx hy hb h₁
  have e₂ := h.adjacent hx hy hp h₂
  rw [show 2 * (2 * b) = 4 * b by ring] at e₂
  have he : d * (2 * (mean F (4 * b) - mean F b)) =
      change g t x y b + change g t x y (2 * b) := by linarith only [e₁, e₂]
  obtain ⟨hlo, hhi⟩ := h.force.fourfold hb hB
  rw [abs_mul, abs_of_nonneg hlo]
  refine (mul_le_mul_of_nonneg_left hhi (abs_nonneg d)).trans ?_
  rw [← abs_of_nonneg (hlo.trans hhi), ← abs_mul, he]
  exact (abs_add_le _ _).trans (add_le_add
    (change_le h.order (fun _ hu => h.integrable _ hu a) hx hy hb h₁)
    (change_le h.order (fun _ hu => h.integrable _ hu a) hx hy hp h₂))

end Secant

end Slide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
