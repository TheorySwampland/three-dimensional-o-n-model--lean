module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Allowance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Pay the contribution from each short-radius error at the original volume and the geometric tail at the signed volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Filter Asymptotics Meet Network Real
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {j b J C d D M k q : ℕ} {v : ℤ}
    {w : ℕ → ℝ} {l : Filter ℕ} {G L δ σ χ W ρ A : ℝ}


theorem absolute (F : Flow.Frame κ) (hM : 3*log F.period+1 ≤ M)
    (hJ : j ≤ J) {P : ℝ} (hP : M ≤ P) :
    |(F.period^j)^3| * (exp (-(M:ℝ)*j) + exp (-P*J)) ≤ 2*exp (-1*j) := by
  have hu : exp (-P*J) ≤ exp (-(M:ℝ)*j) := by
    rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    exact mul_le_mul hP (Nat.cast_le.mpr hJ) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hP)
  have hv : |(F.period^j)^3| = exp ((3*log F.period)*j) := by
    rw [abs_of_pos (pow_pos (pow_pos F.period_pos _) _)]
    conv_rhs =>
      rw [show 3*log F.period*j = ((3:ℕ):ℝ)*((j:ℝ)*log F.period) by push_cast; ring,
        Real.exp_natCast_mul,Real.exp_natCast_mul,Real.exp_log F.period_pos]
  rw [hv,two_mul,mul_add]
  have hh : exp ((3*log F.period)*j)*exp (-(M:ℝ)*j) ≤ exp (-1*j) := by
    rw [← Real.exp_add,Real.exp_le_exp,← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hM]) (Nat.cast_nonneg _)
  exact add_le_add hh ((mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans hh)

theorem inverse (F : Flow.Frame κ) (hv : (v.natAbs:ℝ) ≤ L*W) :
    |((F.period^v)^3)⁻¹| ≤ exp ((3*log F.period*L)*W) := by
  have hp := F.period_pos
  have hl := Real.log_nonneg F.period_gt.le
  have h₁ : F.period^v = exp (v*log F.period) := by
    rw [Real.exp_intCast_mul,Real.exp_log hp]
  have hx : -(v:ℝ) ≤ (v.natAbs:ℝ) := by
    rw [← Int.cast_neg,← Int.cast_natCast]
    exact Int.cast_le.mpr (by omega)
  rw [h₁,abs_of_pos (by positivity),← Real.exp_natCast_mul,← Real.exp_neg]
  push_cast
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (hx.trans hv) hl]

theorem discarded [Fintype κ] (hρ : 0 < ρ) (hd : ρ < 1) (hσ : σ*J ≤ W)
    (hc : Era.charge κ k ρ ≤ exp W) (hq : q ≤ k) (hv : (v.natAbs:ℝ) ≤ L*W) (m : ℕ) :
    |((F.period^v)^3)⁻¹| * (Era.charge κ q ρ * (allowance G W*exp (4*σ*J))^2 * ρ^m) ≤
      exp (overhead F G L * W) * ρ^m := by
  have hm : Era.charge κ q ρ ≤ exp W := by
    refine le_trans ?_ hc
    have hp := sub_pos.mpr hd
    unfold Era.charge
    gcongr
  refine le_trans (mul_le_mul (inverse F hv)
    (mul_le_mul_of_nonneg_right (mul_le_mul hm
      (pow_le_pow_left₀ (by unfold allowance; positivity) (bound_price hσ) 2)
      (sq_nonneg _) (Real.exp_pos _).le) (pow_nonneg hρ.le m))
    (mul_nonneg (mul_nonneg (Project.charge_nonneg κ q hd) (sq_nonneg _)) (pow_nonneg hρ.le m))
    (Real.exp_pos _).le) ?_
  rw [← mul_assoc,← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_add]
  exact le_of_eq (by unfold overhead; push_cast; congr 2; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
