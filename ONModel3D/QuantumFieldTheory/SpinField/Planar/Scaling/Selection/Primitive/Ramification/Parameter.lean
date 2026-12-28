module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Probe.Parameter
public import UniqueCFT.Analysis.Rigidity.Approx.Complete
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Normalize one ramified parameter. A root of the unit is obtained
by Hensel lifting and the resulting change of variable has an invertible
linear term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification

open IsLocalRing PowerSeries
open UniqueCFT.Rigidity.Approx (formal_complete)

variable {e : ℕ}

theorem root_unit (he : 0 < e) {u : PowerSeries ℂ} (hu : IsUnit u) :
    ∃ v : PowerSeries ℂ, IsUnit v ∧ v^e = u := by
  let A := PowerSeries ℂ
  have : IsAdicComplete (maximalIdeal A) A := formal_complete Unit ℂ
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff u) he
  have hcn : c ≠ 0 := fun hz => (hu.map constantCoeff).ne_zero
    (hc.symm.trans (by rw [hz,zero_pow he.ne']))
  let p := Polynomial.X^e - Polynomial.C u
  have hp : p.Monic := Polynomial.monic_X_pow_sub_C _ he.ne'
  have hz : p.eval (C c) ∈ maximalIdeal A := by
    rw [UniqueCFT.Rigidity.Approx.maximal_iff]
    change constantCoeff (p.eval (C c)) = 0
    simp only [p,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_C,map_sub,map_pow,constantCoeff_C,hc,sub_self]
  have hd : IsUnit (p.derivative.eval (C c)) := by
    rw [isUnit_iff_constantCoeff]
    simp only [p,Polynomial.derivative_sub,Polynomial.derivative_X_pow,Polynomial.derivative_C,
      sub_zero,Polynomial.eval_mul,Polynomial.eval_natCast,Polynomial.eval_pow,Polynomial.eval_X,
      map_mul,map_natCast,map_pow,constantCoeff_C]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr he.ne')).mul
      ((isUnit_iff_ne_zero.mpr hcn).pow _)
  obtain ⟨v,hv,_⟩ := HenselianRing.is_henselian p hp (C c) hz
    (hd.map (Ideal.Quotient.mk (maximalIdeal A)))
  have heq : v^e = u := by
    simpa only [Polynomial.IsRoot.def,p,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_C,sub_eq_zero] using hv
  exact ⟨v,(isUnit_pow_iff he.ne').mp (heq.symm ▸ hu),heq⟩

theorem parameter_power {x : PowerSeries ℂ} (hx : x ≠ 0) (hn : ¬ IsUnit x) :
    ∃ e > 0, ∃ τ : PowerSeries ℂ →ₐ[ℂ] PowerSeries ℂ, Function.Injective τ ∧ τ x = X^e := by
  obtain ⟨e,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx irreducible_X
  have he : 0 < e := Nat.pos_of_ne_zero fun h => hn (by rw [hu,h,pow_zero,mul_one]; exact u.isUnit)
  obtain ⟨v,hv,hve⟩ := root_unit he u.isUnit
  let p := v * X
  have hp : constantCoeff p = 0 := by rw [show p = v * X from rfl,map_mul,constantCoeff_X,mul_zero]
  have hd : IsUnit (coeff 1 p) := by
    have h1 : coeff 1 p = coeff 0 v := by
      simpa only [pow_one] using coeff_mul_X_pow v 1 0
    rw [h1,coeff_zero_eq_constantCoeff_apply]
    exact hv.map _
  have hr := HasSubst.substInvOfIsUnit p hd
  let τ : PowerSeries ℂ →ₐ[ℂ] PowerSeries ℂ := substAlgHom hr
  refine ⟨e,he,τ,?_,?_⟩
  · have hl : Function.LeftInverse (subst p) τ := by
      intro y
      unfold τ
      rw [coe_substAlgHom]
      rw [subst_comp_subst_apply hr (HasSubst.of_constantCoeff_zero' hp),
        subst_substInvOfIsUnit_left p hp hd,X_subst]
    exact hl.injective
  have h : x = p^e := by rw [hu,show p = v * X from rfl,mul_pow,hve]
  have ht : τ p = X := by
    unfold τ
    rw [coe_substAlgHom,subst_substInvOfIsUnit_right p hp hd]
  rw [h,map_pow,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification
end
