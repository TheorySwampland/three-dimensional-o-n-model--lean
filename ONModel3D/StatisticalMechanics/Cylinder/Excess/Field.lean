module

public import ONModel3D.StatisticalMechanics.Cylinder.Excess.Telescope
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Secant
import Mathlib.Tactic

/-! Bounds for the first derivative of the two-volume difference down to zero field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Excess

open Filter MeasureTheory
open scoped Topology

variable {N L R : ℕ+} {β ρ m δ ε : ℝ}

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation (fieldFactor total)
open Shape (velocity longitudinal)

def slope (N L : ℕ+) (β ρ m t : ℝ) :=
  velocity N (2*L) β ρ m 1 (4*t) * 4 - 8 * velocity N L β ρ m 1 t

def curvature (N L : ℕ+) (β ρ m t : ℝ) :=
  longitudinal N (2*L) β ρ m 1 (4*t) * 16 - 8 * longitudinal N L β ρ m 1 t

theorem logAt_zero (N L : ℕ+) (β ρ m : ℝ) :
    Shape.logAt N L β ρ m 1 0 = Real.log (Spectral.partition N L β L.val) := by
  simp only [Shape.logAt, Shape.field, mul_zero, zero_div, fieldFactor, zero_mul, Real.exp_zero,
    integral_const, probReal_univ, one_smul, Real.log_one, add_zero, Shape.Z, one_mul]

theorem gap_zero (N L : ℕ+) (β ρ m : ℝ) : gap N L β ρ m 0 = jump N L β := by
  rw [gap, mul_zero, logAt_zero, logAt_zero, jump]

theorem gap_deriv (N L : ℕ+) (β ρ m t : ℝ) :
    HasDerivAt (gap N L β ρ m) (slope N L β ρ m t) t := by
  have h := ((Shape.logAt_deriv N (2*L) β ρ m 1 (4*t)).comp t
    ((hasDerivAt_id' t).const_mul 4)).fun_sub ((Shape.logAt_deriv N L β ρ m 1 t).const_mul 8)
  exact h.congr_deriv (by rw [mul_one]; rfl)

theorem slope_deriv (N L : ℕ+) (β ρ m t : ℝ) :
    HasDerivAt (slope N L β ρ m) (curvature N L β ρ m t) t := by
  have h := (((Shape.velocity_deriv N (2*L) β ρ m 1 (4*t)).comp t
    ((hasDerivAt_id' t).const_mul 4)).mul_const 4).fun_sub ((Shape.velocity_deriv N L β ρ m 1 t).const_mul 8)
  exact h.congr_deriv (by unfold curvature; ring)

theorem velocity_bound (N L : ℕ+) (β t : ℝ) (hρ : 0 < ρ) (hm : 0 < m) :
    |velocity N L β ρ m 1 t| ≤ ρ / m * L.val := by
  have hp := Shape.width_pos L
  have he : |∫ σ, total 0 σ ∂Shape.ensemble N L β ρ m 1 t| ≤
      (Fintype.card (Periodic.T (1 * L.val) L) : ℝ) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := (Fintype.card (Periodic.T (1 * L.val) L) : ℝ))
      ?_).trans_eq (by rw [probReal_univ, mul_one])
    refine ae_of_all _ fun σ => (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ =>
      (PiLp.norm_apply_le _ _).trans_eq (norm_eq_of_mem_sphere (σ i))).trans_eq ?_
    simp
  rw [velocity, Shape.scaleField, abs_mul, abs_of_pos (by positivity : 0 < ρ / (m*(L.val:ℝ)^2))]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [Shape.card_period]
  push_cast
  field_simp

theorem slope_bound (N L : ℕ+) (β t : ℝ) (hρ : 0 < ρ) (hm : 0 < m) :
    |slope N L β ρ m t| ≤ 16*(ρ/m)*L.val := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
    abs_of_pos (by norm_num : (0:ℝ) < 8)]
  refine (add_le_add (mul_le_mul_of_nonneg_right (velocity_bound N (2*L) β (4*t) hρ hm)
    (by norm_num : (0:ℝ) ≤ 4)) (mul_le_mul_of_nonneg_left (velocity_bound N L β t hρ hm)
      (by norm_num : (0:ℝ) ≤ 8))).trans_eq ?_
  rw [twice_val]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Excess
end
