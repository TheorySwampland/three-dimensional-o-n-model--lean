module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cancellation of the inner and outer normalizations

Two covariance estimates share the same first reading. A positive
lower bound on the restoring weight controls that reading even when
the pressure depends on the chosen longitudinal profile.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

theorem cancel {Q M U V f g ρ c C ε : ℝ} (hC : 0 < C) (he : 0 ≤ ε) (hq : 0 < Q)
    (hm : 1 ≤ M) (hqm : Q ≤ M) (hg : |g| ≤ C) (hr : 1 ≤ C * ρ)
    (hu : |U / Q - f * ρ| ≤ C * C * ε) (hv : |V / Q - f * g| ≤ C * C * ε) :
    |c| ≤ |V - c*M| + C^2 * |U| + (1 + C^2) * (C*C*ε) := by
  let d := C*C*ε
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg hC.le hC.le) he
  have hM : 0 < M := zero_lt_one.trans_le hm
  have hgr : |g| ≤ C^2 * |ρ| := by
    refine hg.trans ((le_mul_of_one_le_right hC.le hr).trans ?_)
    rw [← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
  have hf : |f * ρ| ≤ d + |U / Q| := by
    have h := abs_sub_abs_le_abs_sub (f * ρ) (U / Q)
    rw [abs_sub_comm] at h
    exact sub_le_iff_le_add.mp (h.trans hu)
  have hv' : |V / Q| ≤ (1+C^2) * d + C^2 * |U / Q| := by
    refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hv)).trans ?_
    have hfg : |f*g| ≤ C^2 * |f*ρ| := by
      rw [abs_mul, abs_mul, mul_left_comm (C^2)]
      exact mul_le_mul_of_nonneg_left hgr (abs_nonneg _)
    refine (add_le_add le_rfl (hfg.trans (mul_le_mul_of_nonneg_left hf (sq_nonneg _)))).trans_eq ?_
    change d + C^2 * (d + |U/Q|) = _
    ring
  rw [abs_div, abs_div, abs_of_pos hq, div_le_iff₀ hq, add_mul,
    mul_assoc (C^2), div_mul_cancel₀ _ hq.ne'] at hv'
  have hev := (abs_sub_abs_le_abs_sub (c*M) V).trans_eq (abs_sub_comm _ _)
  rw [abs_mul, abs_of_pos hM] at hev
  apply le_of_mul_le_mul_right _ hM
  refine (sub_le_iff_le_add.mp hev).trans ?_
  calc
    _ ≤ |V-c*M| + ((1+C^2)*d*Q + C^2*|U|) := add_le_add le_rfl hv'
    _ = (|V-c*M| + C^2*|U|) + (1+C^2)*d*Q := by ring
    _ ≤ (|V-c*M| + C^2*|U|) * M + (1+C^2)*d*M :=
      add_le_add (le_mul_of_one_le_right (by positivity) hm)
        (mul_le_mul_of_nonneg_left hqm (by positivity))
    _ = _ := (add_mul _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
