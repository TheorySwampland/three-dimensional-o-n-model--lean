module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Definition
import Mathlib.Tactic

/-! Completing the square for a single Gaussian bridge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter
open scoped Topology Matrix NNReal Real

variable {u v s t : ℝ}

def phi (s m y : ℝ) : ℝ := gaussianPDFReal m s.toNNReal y

def amp (s : ℝ) : ℝ := (√(2 * Real.pi * s))⁻¹

def quadratic (s m y : ℝ) : ℝ := -(y - m) ^ 2 / (2 * s)

theorem phi_eq (h : 0 < s) (m y : ℝ) : phi s m y = amp s * Real.exp (quadratic s m y) := by
  rw [phi, gaussianPDFReal_def, Real.coe_toNNReal _ h.le]
  rfl

theorem amp_mul {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c) (h : a * b = c * d) :
    amp a * amp b = amp c * amp d := by
  simp only [amp, ← mul_inv, ← Real.sqrt_mul
    (show 0 ≤ 2 * Real.pi * a by positivity),
    ← Real.sqrt_mul (show 0 ≤ 2 * Real.pi * c by positivity)]
  rw [mul_mul_mul_comm (2 * Real.pi) a, h, mul_mul_mul_comm (2 * Real.pi) c]

theorem scalar_symm (hu : u ∈ Set.Ioo (0 : ℝ) 1) (x y : ℝ) :
    phi (1 - u ^ 2) (u * x) y * phi 1 0 x = phi (1 - u ^ 2) (u * y) x * phi 1 0 y := by
  have h : quadratic (1 - u ^ 2) (u * x) y + quadratic 1 0 x =
      quadratic (1 - u ^ 2) (u * y) x + quadratic 1 0 y := by
    unfold quadratic
    field_simp [(var_pos hu).ne']
    ring
  simp only [phi_eq (var_pos hu), phi_eq one_pos]
  rw [mul_mul_mul_comm, ← Real.exp_add, h, Real.exp_add, mul_mul_mul_comm]

theorem bridge_quadratic (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (x y z : ℝ) :
    quadratic (1 - u ^ 2) (u * x) y + quadratic (1 - v ^ 2) (v * z) y + quadratic 1 0 z =
    quadratic (1 - (u * v) ^ 2) (u * v * x) z +
      quadratic (bridge u v) (center u v x z) y + quadratic 1 0 y := by
  unfold quadratic center bridge
  have hc : 1 - u ^ 2 * v ^ 2 ≠ 0 := by rw [← mul_pow]; exact (var_pos (mul_mem hu hv)).ne'
  simp only [mul_pow]
  field_simp [(var_pos hu).ne', (var_pos hv).ne', hc]
  ring

theorem bridge_scalar (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (x y z : ℝ) :
    phi (1 - u ^ 2) (u * x) y * phi (1 - v ^ 2) (v * z) y * phi 1 0 z =
    phi (1 - (u * v) ^ 2) (u * v * x) z * phi (bridge u v) (center u v x z) y * phi 1 0 y := by
  have ha : amp (1 - u ^ 2) * amp (1 - v ^ 2) =
      amp (1 - (u * v) ^ 2) * amp (bridge u v) :=
    amp_mul (var_pos hu) (var_pos (mul_mem hu hv)) (by
      rw [bridge, mul_div_cancel₀ _ (var_pos (mul_mem hu hv)).ne'])
  simp only [phi_eq (var_pos hu), phi_eq (var_pos hv), phi_eq one_pos,
    phi_eq (var_pos (mul_mem hu hv)), phi_eq (bridge_pos hu hv)]
  rw [mul_mul_mul_comm (amp (1 - u ^ 2)), mul_mul_mul_comm (amp (1 - (u * v) ^ 2)), ha]
  rw [mul_mul_mul_comm _ _ (amp 1), mul_mul_mul_comm _ _ (amp 1)]
  rw [← Real.exp_add, ← Real.exp_add, bridge_quadratic hu hv, Real.exp_add, Real.exp_add]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end
