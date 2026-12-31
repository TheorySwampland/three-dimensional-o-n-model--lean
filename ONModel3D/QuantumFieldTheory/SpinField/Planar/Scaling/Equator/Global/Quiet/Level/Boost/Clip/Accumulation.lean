module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Clip.Gauss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Sweep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Summing a clipped initial condition and clipped angular increments
preserves a common Gaussian scale throughout the grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Clip

open Critical Filter MeasureTheory Real Set
open Recovery.Plane (space)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H}
    {σ L : ℝ} {n : ℕ} {Y : ℝ → Lp ℝ 2 Q.toMeasure}

variable {X Z : Lp ℝ 2 Q.toMeasure} {a b : ℝ}

theorem accumulate (ha : 0 < a) (hb : 0 < b)
    (hx : Tame Q.toMeasure rate (a*σ) X) (hz : Tame Q.toMeasure rate σ Z) :
    Tame Q.toMeasure rate ((a+b)*σ) (X + b • Z : Lp ℝ 2 Q.toMeasure) := by
  have hy : Tame Q.toMeasure rate σ (a⁻¹ • X : Lp ℝ 2 Q.toMeasure) := by
    have h : Tame Q.toMeasure rate (a⁻¹*(a*σ)) (a⁻¹ • X : Lp ℝ 2 Q.toMeasure) :=
      (hx.const_mul (inv_ne_zero ha.ne')).congr (Lp.coeFn_smul a⁻¹ X).symm
    rwa [inv_mul_cancel_left₀ ha.ne'] at h
  have hc : Tame Q.toMeasure rate σ
      ((a/(a+b)) • (a⁻¹ • X) + (b/(a+b)) • Z : Lp ℝ 2 Q.toMeasure) :=
    Polar.tame_convex Q σ hy hz (by positivity : 0 ≤ a/(a+b)) (by positivity : 0 ≤ b/(a+b))
      (by rw [← add_div,div_self (by positivity : a+b ≠ 0)])
  have hh {e : ℝ} (he : 0 < e) {W : Lp ℝ 2 Q.toMeasure}
      (h : Tame Q.toMeasure rate σ W) : Tame Q.toMeasure rate (e*σ) (e • W : Lp ℝ 2 Q.toMeasure) :=
    (h.const_mul he.ne').congr (Lp.coeFn_smul e W).symm
  have h := hh (add_pos ha hb) hc
  have he := (add_pos ha hb).ne'
  rwa [smul_add,smul_smul,smul_smul (a+b),mul_div_cancel₀ _ he,
    mul_div_cancel₀ _ he,smul_inv_smul₀ ha.ne'] at h

theorem normal {i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    (i:ℝ) * (π/n) ≤ π := by
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < n),mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) pi_pos.le

theorem unit_error {R : ℝ} (hb : 0 < b) (hX : ‖X‖ ≤ a * R) (hZ : ‖Z‖ ≤ R) :
    ‖X + b • Z‖ ≤ (a+b) * R := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hb.le,add_mul]
  exact add_le_add hX (mul_le_mul_of_nonneg_left hZ hb.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Clip
end
