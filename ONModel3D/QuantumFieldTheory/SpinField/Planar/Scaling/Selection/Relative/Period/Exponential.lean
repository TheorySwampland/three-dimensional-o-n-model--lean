module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Log

/-! Recover the finite algebra exponential from the real Ward
flow. This comparison uses the nilpotence degree of the jet, not
the dimension of the response space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Terminal Module Finset UniqueCFT.Rigidity
open UniqueCFT.Rigidity.Arc (Jet inducedGroup inducedSpace inducedComplete)

variable {ι : Type} [Fintype ι] {n : ℕ} {D : Operator ι n}

theorem rate_eq (D : Operator ι n) (v : Column ι n) :
    Axis.rate 1 (1+D) v = log D v := by
  let _ := inducedGroup (Column ι n)
  let _ := inducedSpace (Column ι n)
  let R := ((1+D).restrictScalars ℝ).toContinuousLinearMap
  change Ward.generator 1 (n+1) R v = _
  have hp (j : ℕ) (w : Column ι n) : ((1-R)^j) w = ((-D)^j) w := by
    induction j with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
    | succ j ih =>
      rw [pow_succ' (1-R) j,pow_succ' (-D) j,mul_apply_eq_comp,mul_apply_eq_comp,ih]
      change ((-D)^j) w - ((1+D) _) = _
      rw [LinearMap.add_apply,one_apply_eq_self,sub_add_cancel_left,LinearMap.neg_apply]
  simp only [Ward.generator,Ward.logStep,Ward.primitive,log,inv_one,one_smul,one_pow,
    sum_apply,neg_apply,smul_apply,LinearMap.sum_apply,LinearMap.neg_apply,LinearMap.smul_apply,hp]

omit [Fintype ι] in
private theorem scalar (j : ℕ) (v : Column ι n) :
    algebraMap ℂ (Jet ℂ n) ((j.factorial:ℂ)⁻¹) • v = (j.factorial:ℝ)⁻¹ • v := by
  rw [IsScalarTower.algebraMap_smul,← IsScalarTower.algebraMap_smul ℂ ((j.factorial:ℝ)⁻¹) v]
  simp

theorem evolution_log (hd : Infinitesimal D) : evolution (log D) = D := by
  let _ := inducedGroup (Column ι n)
  let _ := inducedSpace (Column ι n)
  let _ := inducedComplete (Column ι n)
  let R := ((1+D).restrictScalars ℝ).toContinuousLinearMap
  let A := Ward.generator 1 (n+1) R
  have hp (j : ℕ) (w : Column ι n) : ((R-1)^j) w = (D^j) w := by
    induction j with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
    | succ j ih =>
      rw [pow_succ' (R-1) j,pow_succ' D j,mul_apply_eq_comp,mul_apply_eq_comp,ih]
      change ((1+D) _) - (D^j) w = _
      rw [LinearMap.add_apply,one_apply_eq_self,add_sub_cancel_left]
  have hz : (R-1)^(n+1) = 0 := by
    ext w : 1
    rw [hp,nilpotent hd,LinearMap.zero_apply,zero_apply]
  have he (j : ℕ) (w : Column ι n) : (A^j) w = ((log D)^j) w := by
    induction j with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
    | succ j ih =>
      rw [pow_succ' A j,pow_succ' (log D) j,mul_apply_eq_comp,mul_apply_eq_comp,ih]
      exact rate_eq _ _
  have hn : A^(n+2) = 0 := by
    ext w : 1
    rw [he,pow_eq_zero_of_le (Nat.le_succ _) (nilpotent (log_infinitesimal hd)),
      LinearMap.zero_apply,zero_apply]
  have h : Ward.flow A 1 = R := Ward.generator_step one_ne_zero hz
  rw [Ward.flow_polynomial hn,Finset.sum_range_succ'] at h
  apply LinearMap.ext
  intro w
  have hw := DFunLike.congr_fun h w
  simp only [one_pow,mul_one,pow_zero,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,
    add_apply,sum_apply,smul_apply,he,one_apply_eq_self] at hw
  change _ + w = w + D w at hw
  rw [add_comm w] at hw
  rw [evolution,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,scalar]
  exact add_right_cancel hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
