module

public import ONModel3D.StatisticalMechanics.LeeYang.Multiplicity
public import ONModel3D.StatisticalMechanics.LeeYang.Leading
public import ONModel3D.StatisticalMechanics.LeeYang.Closed
public import ONModel3D.StatisticalMechanics.LeeYang.Order

/-! Hyperbolicity of the lowest homogeneous part at a base point,
continuity/cone-heat.md, lines 45–47 and 58. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter Polynomial
open scoped Topology
open MvPolynomial (affineLineRestriction)

variable {ι : Type*} {P : MvPolynomial ι ℝ} {d k : ℕ} {a e v : ι → ℝ}

theorem tendsto_part (hP : P.IsHomogeneous d) (he : P.HyperbolicAt e)
    (hk : (affineLineRestriction a e P).rootMultiplicity 0 = k) (x : ι → ℝ) :
    Tendsto (fun u : ℝ => MvPolynomial.eval (a + u • x) P / u^k) (𝓝[≠] 0)
      (𝓝 (MvPolynomial.eval x (part P a k))) := by
  have hd := (le_multiplicity_iff hP he a k).mp hk.ge
  simpa only [line_eval, eval_part] using scale_limit (dvd_line_of_hyperbolic hP he hd x)

theorem hyperbolic_part (hP : P.IsHomogeneous d) (he : P.HyperbolicAt e)
    (hk : (affineLineRestriction a e P).rootMultiplicity 0 = k) :
    (part P a k).HyperbolicAt e := by
  constructor
  · rw [eval_part, ← hk, rootMultiplicity_eq_natTrailingDegree',
      coeff_natTrailingDegree_ne_zero]
    exact line_ne_zero hP he a
  intro x
  let Q (u : ℝ) := C (u^k)⁻¹ * (affineLineRestriction (a + u • x) e P).comp (C u * X)
  have hd (u : ℝ) : (C u * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hdeg (u : ℝ) : (Q u).natDegree ≤ d := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_comp, hP.natDegree_affineLineRestriction_eq _ _ he.1]
    simpa only [mul_one] using Nat.mul_le_mul_left d (hd u)
  have hs (u : ℝ) : (Q u).Splits := ((he.2 _).comp_of_natDegree_le_one (hd u)).C_mul _
  refine splits_of_tendsto (l := 𝓝[≠] (0 : ℝ)) (P := Q)
    (Eventually.of_forall hdeg) (Eventually.of_forall hs) fun t => ?_
  rw [line_eval]
  refine (tendsto_part hP he hk (x + t • e)).congr fun u => ?_
  unfold Q
  rw [eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
    line_eval, smul_add, smul_smul, add_assoc, div_eq_mul_inv, mul_comm]

theorem hyperbolic_part_of_direction (hP : P.IsHomogeneous d) (he : P.HyperbolicAt e)
    (hk : (affineLineRestriction a e P).rootMultiplicity 0 = k) (hv : P.HyperbolicAt v) :
    (part P a k).HyperbolicAt v :=
  hyperbolic_part hP hv ((multiplicity_eq hP he hv a).symm.trans hk)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
