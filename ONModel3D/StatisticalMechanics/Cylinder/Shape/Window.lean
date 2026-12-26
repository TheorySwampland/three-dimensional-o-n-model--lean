module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Physical
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Infinity
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Secant
import Mathlib.Tactic

/-! Inputs on the positive-field window. The two upper values replace any estimate on a derivative at that endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor total)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]

def Estimate (N : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (a b : ℕ+ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L in widths, ∀ t ∈ Set.Icc (a L) (2 * b L),
    b L ^ 2 * |longitudinal N L β ρ m r t - d N * curvature r t| ≤ ε

def High (N : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℕ+ → ℝ) : Prop :=
  Tendsto (fun L => logAt N L β ρ m r (t L) - r * logAt N L β ρ m 1 (t L)) widths (𝓝 0)

structure Window (N : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (a b : ℕ+ → ℝ) : Prop where
  small : Tendsto a widths (𝓝[>] 0)
  large : Tendsto (fun L => (L.val : ℝ) * a L) widths atTop
  far : Tendsto b widths atTop
  endpoint : SmallEndpoint N β ρ m r a
  cube : SmallEndpoint N β ρ m 1 a
  estimate : Estimate N β ρ m r a b
  unit : Estimate N β ρ m 1 a b
  high : High N β ρ m r b
  twice : High N β ρ m r (fun L => 2 * b L)

variable {a b : ℕ+ → ℝ}

theorem High.limit (h : High N β ρ m r b) (hb : Tendsto b widths atTop) :
    Tendsto (fun L => defect N L β ρ m r (b L)) widths (𝓝 0) := by
  have hh := ((thermal_limit (NeZero.pos r)).comp hb).sub
    (((thermal_limit Nat.one_pos).comp hb).const_mul (r:ℝ))
  have he := Tendsto.sub h (hh.const_mul (d N))
  rw [mul_zero, sub_zero, mul_zero, sub_zero] at he
  exact he

theorem Window.error (h : Window N β ρ m r a b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in widths, ∀ t ∈ Set.Icc (a L) (2 * b L), b L ^ 2 *
      |residual N L β ρ m r t - r * residual N L β ρ m 1 t| ≤ ε := by
  have hr : 0 < 1 + (r:ℝ) := by positivity
  have hδ := div_pos he hr
  filter_upwards [h.estimate _ hδ, h.unit _ hδ] with L h₁ h₂ t ht
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg (b L))).trans ?_
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r : 0 ≤ (r:ℝ)), mul_add, mul_left_comm (b L ^ 2)]
  refine (add_le_add (h₁ t ht) (mul_le_mul_of_nonneg_left (h₂ t ht)
    (Nat.cast_nonneg r))).trans_eq ?_
  rw [← one_add_mul, mul_div_cancel₀ _ hr.ne']

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
