module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.PeakPower
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Operator bounds for the transfer polynomials -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open scoped Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

/-- A transfer polynomial is uniformly bounded on a positive contraction. -/
theorem aeval_test_bound (A : E →L[ℂ] E) (hp : A.IsPositive) (hn : ‖A‖ ≤ 1)
    (odd : Bool) (m : ℕ) :
    ‖Polynomial.aeval A (test odd m)‖ ≤ 7 * (mass + 1) := by
  obtain ⟨a, ha, Φ, hnorm, hdiag⟩ := basis A hp hn
  have hm := mass_pos
  rw [← hnorm, ← Polynomial.aeval_algHom_apply Φ, hdiag, aeval_diagonal,
    Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
  exact fun i => test_real_bound odd m ⟨(ha i).1, (ha i).2.trans (by norm_num)⟩

/-- Applying a power after subtracting the value at one controls the error on the
whole spectrum of a positive contraction. -/
theorem aeval_test_power_bound (A : E →L[ℂ] E) (hp : A.IsPositive) (hn : ‖A‖ ≤ 1)
    (odd : Bool) (m n : ℕ) :
    ‖(Polynomial.aeval A (test odd m) - (test odd m).eval 1 • 1) * A^n‖ ≤
      slope * (((m : ℝ) + 1) / ((n : ℝ) + 1)) := by
  obtain ⟨a, ha, Φ, hnorm, hdiag⟩ := basis A hp hn
  have hs := slope_pos
  have hconstant : Φ ((test odd m).eval 1 • (1 : E →L[ℂ] E)) =
      Matrix.diagonal (fun _ => (test odd m).eval 1) := by
    rw [map_smul, map_one, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    simp [Pi.smul_def]
  rw [← hnorm, map_mul, map_sub, map_pow, hconstant, ← Polynomial.aeval_algHom_apply Φ,
    hdiag, aeval_diagonal, Matrix.diagonal_sub, Matrix.diagonal_pow,
    Matrix.diagonal_mul_diagonal, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
  exact fun i => test_power_bound odd m n (ha i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
