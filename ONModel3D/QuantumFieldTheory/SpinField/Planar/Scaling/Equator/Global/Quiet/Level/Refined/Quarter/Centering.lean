module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalizing the source changes the scalar in the pairing.
Testing the identity bounds the discrepancy between that scalar
and any chosen centering of the doubled vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter

open ContinuousLinearMap
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)
open scoped Real InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y u v : H} {m d ε : ℝ}
    {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}

theorem Pairs.normalize (p : Pairs h h' x u 1) {r : ℝ} (hr : 0 < r) :
    Pairs h h' (((r⁻¹:ℝ):ℂ) • x) u (r^2) := by
  intro A hA
  have he := p A hA
  rw [Complex.ofReal_one,one_mul] at he
  rw [← he,Read.Mix.expect_smul,Complex.ofReal_pow,Complex.ofReal_inv,
    ← mul_assoc,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')),one_mul]

theorem Pairs.balance (p : Pairs h h' x u m) (q : Pairs h h' y v m)
    (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : ‖((2:ℂ)⁻¹) • (u+v) - (d:ℂ) • Ω‖ ≤ ε) : |m-d| ≤ ε := by
  have hh : ‖test h h' 1 (π/2)‖ ≤ 1 := by
    have hh := test_norm h h' (one_mem M)
    rw [star_one,one_apply_eq_self,hΩ,one_mul] at hh
    exact le_of_sq_le_sq (by simpa using hh) zero_le_one
  have hi := (norm_inner_le_norm (𝕜 := ℂ) (test h h' 1 (π/2)) (((2:ℂ)⁻¹) • (u+v) - (d:ℂ) • Ω)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hh).trans he)
  have hu (z : H) (hz : ‖z‖ = 1) : expect z 1 = 1 := by
    rw [expect_apply,one_apply_eq_self,inner_self_eq_norm_sq_to_K,hz]
    simp
  rw [inner_sub_right,inner_smul_right,inner_smul_right,inner_add_right,
    ← p 1 (one_mem M),← q 1 (one_mem M),← vacuum_pair h h' (one_mem M),hu _ hx,hu _ hy,hu _ hΩ,
    mul_one,mul_one,← two_mul,inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0),
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hi
  exact hi

theorem Pairs.centered (p : Pairs h h' x u m) (q : Pairs h h' y v m)
    (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hm : 1 ≤ m)
    (he : ‖((2:ℂ)⁻¹) • (u+v) - (d:ℂ) • Ω‖ ≤ ε) : Even M Ω x y (2*ε) := by
  have hh := p.balance q hΩ hx hy he
  refine p.even q hΩ hm ((norm_sub_le_norm_sub_add_norm_sub _ ((d:ℂ) • Ω) _).trans ?_)
  rw [two_mul]
  refine add_le_add he ?_
  rw [← sub_smul,norm_smul,hΩ,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_sub_comm]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter
