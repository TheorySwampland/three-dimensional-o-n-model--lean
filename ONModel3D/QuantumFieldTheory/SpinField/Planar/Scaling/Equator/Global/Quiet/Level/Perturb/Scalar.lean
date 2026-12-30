module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Twist
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Adding a real scalar to an entire perturbation multiplies its cocycle
by a scalar character. At half a period this normalizes the new vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Perturb

open Complex
open NormedSpace (normalize)
open UniqueCFT.Modular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {V A W : ℂ → H →L[ℂ] H}

def shiftedOrbit (V : ℂ → H →L[ℂ] H) (a : ℝ) (z : ℂ) := V z + (a:ℂ) • 1

def shiftedCocycle (A : ℂ → H →L[ℂ] H) (a : ℝ) (z : ℂ) := exp (z * (I * a)) • A z

private theorem phase_deriv (a : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => exp (w * (I * a))) (exp (z * (I * a)) * (I * a)) z := by
  have h := ((hasDerivAt_id' z).mul_const (I * a)).cexp
  rwa [one_mul] at h

theorem Twist.scalar (T : Twist h h' V A W) (a : ℝ) :
    Twist h h' (shiftedOrbit V a) (shiftedCocycle A a) (shiftedCocycle W (-a)) where
  orbit := T.orbit.add (Orbit.const _)
  self z := by rw [shiftedOrbit,shiftedOrbit,star_add,T.self,star_smul,star_one,star_def,conj_ofReal]
  zero := by rw [shiftedCocycle,zero_mul,exp_zero,one_smul,T.zero]
  deriv z := by
    refine ((phase_deriv a z).smul (T.deriv z)).congr_deriv ?_
    rw [shiftedCocycle,shiftedOrbit,smul_add,mul_add,smul_mul_assoc,smul_smul]
    congr 1
    rw [mul_smul_comm,mul_one,smul_smul,mul_comm (I * a)]
  back z := by
    refine ((phase_deriv (-a) z).smul (T.back z)).congr_deriv ?_
    rw [shiftedCocycle,shiftedOrbit,smul_add,add_mul,smul_smul,smul_mul_assoc (I * a),
      one_mul,mul_smul_comm,smul_smul,neg_add,smul_neg,ofReal_neg]
    simp only [mul_neg,neg_smul,mul_comm (I * a)]
  right z := by
    rw [shiftedCocycle,shiftedCocycle,smul_mul_assoc,mul_smul_comm,smul_smul,T.right,← exp_add,
      ofReal_neg,mul_neg,mul_neg,add_neg_cancel,exp_zero,one_smul]
  left z := by
    rw [shiftedCocycle,shiftedCocycle,smul_mul_assoc,mul_smul_comm,smul_smul,T.left,← exp_add,
      ofReal_neg,mul_neg,mul_neg,neg_add_cancel,exp_zero,one_smul]

theorem Twist.vector_ne_zero (T : Twist h h' V A W) (hΩ : ‖Ω‖ = 1) (z : ℂ) : A z Ω ≠ 0 := by
  intro hz
  have h₀ : Ω = 0 := calc
    Ω = W z (A z Ω) := by rw [← mul_apply_eq_comp,T.left,one_apply_eq_self]
    _ = 0 := by rw [hz,map_zero]
  exact one_ne_zero (hΩ.symm.trans (by rw [h₀,norm_zero]))

omit [CompleteSpace H] in
theorem shifted_normalize (A : ℂ → H →L[ℂ] H) (hn : A (Real.pi * I) Ω ≠ 0) :
    shiftedCocycle A (Real.log ‖A (Real.pi * I) Ω‖ / Real.pi) (Real.pi * I) Ω =
      normalize (A (Real.pi * I) Ω) := by
  have he (u : ℝ) :
      (Real.pi:ℂ) * I * (I * ((u/Real.pi:ℝ):ℂ)) = ((-u:ℝ):ℂ) := by
    rw [← mul_assoc,mul_assoc (Real.pi:ℂ),I_mul_I,ofReal_div,ofReal_neg]
    have hπ : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  rw [shiftedCocycle,he,← ofReal_exp,Real.exp_neg,Real.exp_log (norm_pos_iff.mpr hn),
    _root_.smul_apply,coe_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Perturb
