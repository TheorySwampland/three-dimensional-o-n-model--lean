module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Local.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! When the quadratic-box error threshold fails, the uniform two-unit comparison absorbs the finite initial segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Real (exp)

variable {b η F K : ℝ} {i M : ℕ}

def boxPrice (F η : ℝ) :=
  max (F*exp 1/η * boxAllowance) (2/((η/boxAllowance)^2))

theorem boxPrice_pos (F : ℝ) (hη : 0 < η) : 0 < boxPrice F η :=
  (div_pos zero_lt_two (pow_pos (div_pos hη boxAllowance_pos) _)).trans_le (le_max_right _ _)

theorem quadratic_small (hb : 2 ≤ b) (hM : 0 < M) (hη : 0 < η)
    (hK : 0 ≤ K) (hk : K ≤ boxAllowance * b^(i/2))
    (hs : ((b^M)⁻¹)^i ≤ (η/boxAllowance)^2) :
    K*((b^M)⁻¹)^i ≤ η := by
  let d := ((b^M)⁻¹)^i
  have hb₁ := one_le_two.trans hb
  have hp := zero_lt_one.trans_le hb₁
  have hd : 0 < d := by unfold d; positivity
  have he : (b^(i/2))^2*d ≤ 1 := by
    unfold d
    rw [inv_pow,← div_eq_mul_inv,div_le_one (by positivity),← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ hb₁ ((by omega : i/2*2 ≤ i).trans (Nat.le_mul_of_pos_left i hM))
  have h₀ := boxAllowance_pos
  have h₁ : (K*d)^2 ≤ η^2 := calc
    _ ≤ (boxAllowance * b^(i/2) * d)^2 :=
      pow_le_pow_left₀ (mul_nonneg hK hd.le) (mul_le_mul_of_nonneg_right hk hd.le) _
    _ = (b^(i/2))^2*d * (boxAllowance^2*d) := by ring
    _ ≤ boxAllowance^2*d := mul_le_of_le_one_left (by positivity) he
    _ ≤ boxAllowance^2*(η/boxAllowance)^2 := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = η^2 := by field_simp
  exact le_of_sq_le_sq h₁ hη.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
