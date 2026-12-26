module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Flat
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Drive
import Mathlib.Tactic

/-! A bounded rescaling of the upper field does not affect the magnetization at the lower field precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor total)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]
variable {a b : ℕ+ → ℝ}
open Excess (upper lower)
variable {δ : ℝ}

theorem Estimate.near (he : Estimate N β ρ m r a b) (hs : Span a b)
    {U : ℕ+ → ℕ+} (hU : Tendsto U widths widths) {t : ℕ+ → ℝ}
    (ht : ∀ᶠ L in widths, t L ∈ Set.Icc (b (U L)/4) (2 * b (U L))) :
    Tendsto (fun L => a (U L) * (velocity N (U L) β ρ m r (t L) -
      velocity N (U L) β ρ m r (b (U L)))) widths (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht, hU.eventually hs.positive, hU.eventually hs.product,
    hU.eventually (he.move hs (half_pos hε))] with L h h₀ h₁ h₂
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos h₀.1]
  refine (mul_le_mul_of_nonneg_left (h₂ _ h) h₀.1.le).trans_lt ?_
  rw [mul_left_comm]
  exact (mul_le_of_le_one_right (half_pos hε).le h₁).trans_lt (half_lt_self hε)

theorem Estimate.near_id (he : Estimate N β ρ m r a b) (hs : Span a b)
    {t : ℕ+ → ℝ} (ht : ∀ᶠ L in widths, t L ∈ Set.Icc (b L/4) (2 * b L)) :
    Tendsto (fun L => a L * (velocity N L β ρ m r (t L) - velocity N L β ρ m r (b L)))
      widths (𝓝 0) :=
  he.near hs (U := id) tendsto_id ht

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
