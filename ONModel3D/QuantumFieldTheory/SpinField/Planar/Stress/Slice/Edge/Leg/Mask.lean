module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Absolute

/-!
# Single-contact estimates for weighted magnetic sums

A weight may be supported on a union over any spectator labels.
The estimates use only its pointwise size and support.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

namespace Slice.Leg

variable {n : ℕ} {p d A : ℝ} {L : Set (Config 2 (n+1))}

theorem masked_cost (hp : 0 < p) (hp' : p < 3) (hL : IsCompact L) (hd : 0 ≤ d) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : Spacing, t.val ≤ 1 → ∀ u : ℝ, t.val ≤ u →
      ∀ (j : Fin 3) (s : Bool) (F : Config 2 (n+1) → ℝ), AEStronglyMeasurable F volume →
        (∀ᵐ Y, F Y ≠ 0 → (∃ k, Y ∈ region L ((d+2)*u) k) ∧
          |F Y| ≤ A * density p ((Real.sqrt 2 * t.val) • faceDirection j s) Y) →
        Integrable F ∧ |t.val ^ p * ∫ Y, F Y| ≤ D * u ^ 3 := by
  obtain ⟨D,hD,hc⟩ := sum_cost hp hp' hL hd hA
  refine ⟨D,hD,?_⟩
  intro t ht u hu j s F hm hb
  let v := (Real.sqrt 2 * t.val) • faceDirection j s
  let r := (d+2)*u
  have hpw := Real.rpow_pos_of_pos t.property p
  have hi := density_integrable hp hp' hL v
  have hh : ∀ᵐ Y, t.val ^ p * F Y ≠ 0 → (∃ k, Y ∈ region L r k) ∧
      |t.val ^ p * F Y| ≤ A * (t.val ^ p * density p v Y) := by
    filter_upwards [hb] with Y hY hne
    obtain ⟨hk,hle⟩ := hY (ne_zero_and_ne_zero_of_mul hne).2
    rw [abs_mul, abs_of_nonneg hpw.le, mul_left_comm A]
    exact ⟨hk,mul_le_mul_of_nonneg_left hle hpw.le⟩
  have hm' : AEStronglyMeasurable (fun Y => t.val ^ p * F Y) volume :=
    aestronglyMeasurable_const.mul hm
  obtain ⟨hi',hle⟩ := integral_cover hm' (region L r) (measurable_region hL r)
    (fun Y => A * (t.val ^ p * density p v Y))
    (fun Y => mul_nonneg hA (mul_nonneg hpw.le (density_nonneg _ _ Y)))
    (fun k => ((hi.mono_set (region_sub L r k)).const_mul _).const_mul _) hh
  constructor
  · simpa only [inv_mul_cancel_left₀ hpw.ne'] using hi'.const_mul (t.val ^ p)⁻¹
  · rw [← integral_const_mul, ← Real.norm_eq_abs]
    simp only [← Real.norm_eq_abs] at hle
    exact (norm_integral_le_integral_norm _).trans (hle.trans (hc t ht u hu j s))

/-- The angular and color sums preserve the cubic power. -/
theorem cubic_sum (Δ B C : ℝ) (hp' : p < 3) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (t : Spacing) (u : ℝ), 0 ≤ u →
      ∀ X : (Fin n → Fin 2) → (Fin 3 × Fin 3) → Fin 3 → Bool → Fin 2 → ℝ,
        (∀ l b j s i, |t.val ^ p * X l b j s i| ≤ C * u ^ 3) →
        |∑ l, ∑ b, (-(3 * Δ) / (8 * Real.pi * B)) *
          ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) *
            ∑ j, ∑ s, weight (Insertion.pair b) j s * ∑ i, X l b j s i| ≤
          D * (t.val ^ (2*Δ - 3 - p) * u ^ 3) := by
  obtain ⟨D,hD,hs⟩ := Slice.sum_bound Δ B p C n
  refine ⟨D,hD,?_⟩
  intro t u hu X
  have hne : 6 - 2*p ≠ 0 := by linarith
  specialize hs t (u ^ (3 / (6-2*p))) (Real.rpow_nonneg hu _) X
  rw [← Real.rpow_mul hu, div_mul_cancel₀ _ hne] at hs
  simpa only [← Real.rpow_natCast u 3, Nat.cast_ofNat] using hs

end Slice.Leg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
