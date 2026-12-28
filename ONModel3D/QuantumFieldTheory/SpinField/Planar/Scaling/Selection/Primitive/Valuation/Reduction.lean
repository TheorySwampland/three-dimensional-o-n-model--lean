module

public import UniqueCFT.Analysis.Rigidity.Arc.Derivative
public import Mathlib.RingTheory.PowerSeries.Derivative

/-! Reduction of a formal parameter to a finite jet commutes with
differentiation when the derivative lands one order lower. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation

open PowerSeries UniqueCFT.Rigidity.Arc

variable {K : Type} [Field K]

def reduction (n : ℕ) : PowerSeries K →+* Jet K n where
  toFun p := Jet.mk n (trunc (n+1) p)
  map_zero' := by rw [map_zero,map_zero]
  map_one' := by rw [trunc_one,map_one]
  map_add' p q := by rw [map_add,map_add]
  map_mul' p q := by
    rw [← map_mul,Jet.mk_eq_iff,Polynomial.X_pow_dvd_iff]
    intro m hm
    rw [Polynomial.coeff_sub,coeff_trunc,ite_eq_left hm,sub_eq_zero,
      coeff_mul_eq_coeff_trunc_mul_trunc p q hm,← Polynomial.coe_mul,Polynomial.coeff_coe]

theorem reduction_apply (n : ℕ) (p : PowerSeries K) :
    reduction n p = Jet.mk n (trunc (n+1) p) := rfl

theorem reduction_surjective (n : ℕ) : Function.Surjective (reduction (K := K) n) := by
  intro u
  obtain ⟨p,rfl⟩ := Jet.mk_surjective n u
  refine ⟨(p : PowerSeries K),?_⟩
  rw [reduction_apply,Jet.mk_eq_iff,Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [Polynomial.coeff_sub,coeff_trunc,ite_eq_left hm,Polynomial.coeff_coe,sub_self]

theorem reduction_zero (n : ℕ) (p : PowerSeries K) :
    reduction n p = 0 ↔ ∀ j ≤ n, coeff j p = 0 := by
  rw [reduction_apply,Jet.mk_zero_iff,Polynomial.X_pow_dvd_iff]
  simp only [Nat.lt_succ_iff,coeff_trunc]
  exact forall_congr' fun j => forall_congr' fun hj => by rw [ite_eq_left hj]

theorem constant_reduction (n : ℕ) (p : PowerSeries K) :
    Jet.constant K n (reduction n p) = constantCoeff p := by
  rw [reduction_apply,Jet.constant_mk,coeff_trunc,ite_eq_left (Nat.succ_pos _),
    coeff_zero_eq_constantCoeff_apply]

theorem project_reduction (n : ℕ) (p : PowerSeries K) :
    Jet.project n (reduction (n+1) p) = reduction n p := by
  rw [reduction_apply,reduction_apply,Jet.project,Jet.truncate_mk,
    Jet.mk_eq_iff,Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [Polynomial.coeff_sub,coeff_trunc,coeff_trunc,ite_eq_left (Nat.lt_succ_of_lt hm),
    ite_eq_left hm,sub_self]

theorem dot_reduction (n : ℕ) (p : PowerSeries K) :
    Jet.dot n (reduction (n+1) p) = reduction n (derivative p) := by
  rw [reduction_apply,Jet.dot_mk,reduction_apply,trunc_derivative]

theorem dot_project (n : ℕ) (p : Jet K (n+2)) :
    Jet.dot n (Jet.project (n+1) p) = Jet.project n (Jet.dot (n+1) p) := by
  obtain ⟨q,rfl⟩ := Jet.mk_surjective _ p
  rw [Jet.project,Jet.project,Jet.truncate_mk,Jet.dot_mk,Jet.dot_mk,Jet.truncate_mk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation
end
