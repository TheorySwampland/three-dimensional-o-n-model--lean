module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Projection.Cover
public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! On the base of a finite projection a monomial change of parameters
with independent exponents detects convergence. The inverse estimate
uses only a linear bound on the total degree after substitution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection

open MvPowerSeries
open UniqueCFT.Rigidity.Approx (Conv)

variable {β γ : Type} [Fintype β] (m : β → γ →₀ ℕ)

def exponent (d : β →₀ ℕ) : γ →₀ ℕ := ∑ i, d i • m i

omit [Fintype β] in
theorem monomial_center (hm : ∀ i, m i ≠ 0) (i : β) :
    constantCoeff (monomial (m i) (1:ℂ)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_monomial_ne (hm i).symm]

def monomialTarget (hm : ∀ i, m i ≠ 0) : Formal β →ₐ[ℂ] Formal γ :=
  substAlgHom (hasSubst_of_constantCoeff_zero (monomial_center m hm))

variable {m} (hm : ∀ i, m i ≠ 0) (hi : Function.Injective (exponent m))

theorem target_local : IsLocalHom (monomialTarget m hm) := by
  constructor
  intro x hx
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
  intro he
  apply (hx.map constantCoeff).ne_zero
  unfold monomialTarget
  rw [substAlgHom_apply]
  exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero (monomial_center m hm))
    (monomial_center m hm) he

private theorem monomial_product (d : β →₀ ℕ) :
    d.prod (fun i j => (monomial (m i) (1:ℂ)) ^ j) = monomial (exponent m d) 1 := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [monomial_pow,one_pow,prod_monomial,Finset.prod_const_one,exponent]

include hi in
theorem target_coeff (p : Formal β) (d : β →₀ ℕ) :
    coeff (exponent m d) (monomialTarget m hm p) = coeff d p := by
  rw [monomialTarget,substAlgHom_apply,coeff_subst
    (hasSubst_of_constantCoeff_zero (monomial_center m hm)),finsum_eq_single _ d]
  · rw [monomial_product,coeff_monomial_same,smul_eq_mul,mul_one]
  intro e he
  rw [monomial_product,coeff_monomial_ne (hi.ne he.symm),smul_zero]

include hi in
theorem target_injective : Function.Injective (monomialTarget m hm) := by
  intro p q hp
  ext d
  rw [← target_coeff hm hi p d,← target_coeff hm hi q d,hp]

theorem degree_exponent (d : β →₀ ℕ) :
    (exponent m d).degree ≤ Finset.univ.sup (fun i => (m i).degree) * d.degree := by
  rw [exponent,map_sum,Finsupp.degree_eq_sum d,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_nsmul,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_right _ (Finset.le_sup (f := fun i => (m i).degree) (Finset.mem_univ i))

include hi in
theorem reflects (p : Formal β) (h : Conv (monomialTarget m hm p)) : Conv p := by
  classical
  obtain ⟨r,hr,B,hb⟩ := h.bound
  let M := Finset.univ.sup (fun i => (m i).degree)
  refine ⟨r^M,pow_pos hr.1 _,B,fun s => ?_⟩
  refine le_trans ?_ (hb (s.image (exponent m)))
  rw [Finset.sum_image hi.injOn]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [target_coeff hm hi,← pow_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hr.1.le hr.2 (degree_exponent d)) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection
end
