module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Chord

/-!
# Radial two-spin packets

The coefficient travels with the two transformed points. Its product
with their singular two-point power is unchanged by the step.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction Stress.Geometry QFTInfra.CFT Insertion.Radial
open QFTInfra.Field.CorrelationFunction


namespace Plane

/-- A weighted pair in the punctured half-radius ball. -/
structure Atom where
  point : Config 2 2
  label : Fin 2 → Fin 2
  coeff : ℝ
  distinct : Function.Injective point
  nonzero : ∀ i, point i ≠ 0
  inner : ∀ i, radius (point i) ≤ 1 / 2

namespace Atom

variable (a b : Atom) (Δ : ℝ)

def magnetic : Word where
  length := 2
  label := a.label
  point := a.point
  distinct := a.distinct
  nonzero := a.nonzero
  inside i := lt_of_le_of_lt (a.inner i) (by norm_num)

def push : Atom where
  point := step ∘ a.point
  label := a.label
  coeff := a.coeff * ∏ i, radius (step (a.point i)) ^ (2 * Δ)
  distinct := step_injective.comp a.distinct
  nonzero i := step_ne (a.inner i)
  inner i := step_inside (a.inner i)

theorem push_outer : (a.push Δ).magnetic.outer = plane 2 ∘ a.point := by
  change (inversion ∘ (step ∘ a.point)) = _
  funext i
  exact inv_twice _

theorem push_coeff :
    (a.push Δ).coeff = a.coeff * (a.push Δ).magnetic.scale Δ := rfl

theorem scale_le_one (hΔ : 0 ≤ Δ) : a.magnetic.scale Δ ≤ 1 := by
  apply Finset.prod_le_one₀
  · exact fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  · exact fun i _ => Real.rpow_le_one (Real.sqrt_nonneg _)
      (a.magnetic.inside i).le (by positivity)

theorem push_coeff_le (hΔ : 0 ≤ Δ) : |(a.push Δ).coeff| ≤ |a.coeff| := by
  rw [push_coeff, abs_mul, abs_of_pos ((a.push Δ).magnetic.scale_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((a.push Δ).scale_le_one Δ hΔ)

def peak : ℝ := radius (a.point 0 - a.point 1) ^ (-2 * Δ)

theorem peak_nonneg : 0 ≤ a.peak Δ := Real.rpow_nonneg (Real.sqrt_nonneg _) _

theorem push_peak : (a.push Δ).magnetic.scale Δ * (a.push Δ).peak Δ = a.peak Δ := by
  let b := radius (step (a.point 0)) * radius (step (a.point 1))
  have hb : 0 < b := mul_pos (radius_pos (step_ne (a.inner _))) (radius_pos (step_ne (a.inner _)))
  have hm : (a.push Δ).magnetic.scale Δ = b ^ (2 * Δ) := by
    change (∏ i, radius (step (a.point i)) ^ (2 * Δ)) = _
    rw [Fin.prod_univ_two]
    exact (Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).symm
  have he : (a.push Δ).peak Δ = a.peak Δ * b ^ (-2 * Δ) := by
    unfold peak
    change radius (step (a.point 0) - step (a.point 1)) ^ (-2 * Δ) = _
    rw [chord (a.inner _) (a.inner _)]
    exact Real.mul_rpow (Real.sqrt_nonneg _) hb.le
  rw [hm, he, mul_left_comm, ← Real.rpow_add hb, show 2 * Δ + -2 * Δ = 0 by ring,
    Real.rpow_zero, mul_one]

/-- A scalar majorant for every iterate. -/
def cost : ℝ := |a.coeff| * (1 + a.peak Δ)

theorem cost_nonneg : 0 ≤ a.cost Δ :=
  mul_nonneg (abs_nonneg _) (add_nonneg zero_le_one (a.peak_nonneg _))

theorem push_cost (hΔ : 0 ≤ Δ) : (a.push Δ).cost Δ ≤ a.cost Δ := by
  rw [cost, cost, mul_add, mul_add, mul_one, mul_one]
  refine add_le_add (a.push_coeff_le Δ hΔ) (le_of_eq ?_)
  rw [push_coeff, abs_mul, abs_of_pos ((a.push Δ).magnetic.scale_pos _), mul_assoc,
    push_peak]

end Atom
end Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
