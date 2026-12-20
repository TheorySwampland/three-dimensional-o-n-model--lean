module

public import ONModel3D.StatisticalMechanics.LeeYang.Line
public import ONModel3D.StatisticalMechanics.LeeYang.Variation

/-! A monic restriction with moving base point, continuity/cone-heat.md,
lines 45–47. The outer variable runs along the hyperbolic direction,
and the inner variable moves the base point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Polynomial
open MvPolynomial (affineLineRestriction)

variable {ι : Type*} {P : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}

def moving (P : MvPolynomial ι ℝ) (x v e : ι → ℝ) : ℝ[X][X] :=
  C (C (MvPolynomial.eval e P)⁻¹) *
    affineLineRestriction (fun i => C (x i) + C (v i) * X)
      (C ∘ e) (MvPolynomial.map C P)

theorem specialize_moving (P : MvPolynomial ι ℝ) (x v e : ι → ℝ) (u : ℝ) :
    specialize (moving P x v e) u =
      C (MvPolynomial.eval e P)⁻¹ * affineLineRestriction (x + u • v) e P := by
  rw [moving, specialize, Polynomial.map_mul, Polynomial.map_C, coe_evalRingHom, eval_C]
  apply congrArg (C (MvPolynomial.eval e P)⁻¹ * ·)
  have he : ((mapRingHom (evalRingHom u)).comp C).comp C = C := by
    ext a
    simp
  unfold affineLineRestriction
  rw [← coe_mapRingHom, MvPolynomial.map_eval₂Hom, MvPolynomial.eval₂Hom_map_hom, he]
  simp only [coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X, Function.comp_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm u]

theorem natDegree_moving (hp : P.IsHomogeneous d) (he : MvPolynomial.eval e P ≠ 0)
    (x v : ι → ℝ) : (moving P x v e).natDegree = d := by
  rw [moving, natDegree_C_mul (C_ne_zero.mpr (inv_ne_zero he))]
  apply (hp.map C).natDegree_affineLineRestriction_eq
  rw [← MvPolynomial.map_eval]
  exact C_ne_zero.mpr he

theorem monic_moving (hp : P.IsHomogeneous d) (he : MvPolynomial.eval e P ≠ 0)
    (x v : ι → ℝ) : (moving P x v e).Monic := by
  rw [Monic.def, leadingCoeff, natDegree_moving hp he, moving, coeff_C_mul,
    (hp.map C).coeff_affineLineRestriction, ← MvPolynomial.map_eval, ← C_mul,
    inv_mul_cancel₀ he, map_one]

theorem constant_moving (P : MvPolynomial ι ℝ) (x v e : ι → ℝ) :
    (moving P x v e).coeff 0 =
      C (MvPolynomial.eval e P)⁻¹ * affineLineRestriction x v P := by
  apply Polynomial.funext
  intro u
  rw [← coeff_specialize, specialize_moving, coeff_zero_eq_eval_zero, eval_mul,
    eval_mul, eval_C, eval_C, line_zero, line_eval]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
end
