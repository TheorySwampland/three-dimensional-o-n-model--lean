module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Rotation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The offset kernel of embedding/polynomial.md, lines 53–65.
Moving the generator to the other argument in the second derivative
leaves exactly one copy of the generator on each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Generator

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (B : Generator E)

def twist (δ u : ℝ) (x y : E) : ℝ :=
  (1 - δ) * ⟪x, y⟫_ℝ + δ * ⟪B.rotation (u / δ) x, y⟫_ℝ

theorem twist_zero (δ : ℝ) (x y : E) : B.twist δ 0 x y = ⟪x, y⟫_ℝ := by
  rw [twist, zero_div, B.rotation_zero_apply, sub_mul, one_mul, sub_add_cancel]

theorem twist_sub (δ a c : ℝ) (x y : E) :
    B.twist δ (a - c) x y =
      (1 - δ) * ⟪x, y⟫_ℝ + δ * ⟪B.rotation (a / δ) x, B.rotation (c / δ) y⟫_ℝ := by
  rw [twist, ← (B.rotation (c / δ)).inner_map_map (B.rotation ((a - c) / δ) x) y,
    ← B.rotation_add_apply, sub_div, add_comm (c / δ), sub_add_cancel]

theorem twist_neg (δ u : ℝ) (x y : E) : B.twist δ (-u) x y = B.twist δ u y x := by
  rw [← zero_sub u, B.twist_sub, zero_div, B.rotation_zero_apply, twist,
    real_inner_comm x y, real_inner_comm x (B.rotation (u / δ) y)]

theorem continuous_twist (δ : ℝ) :
    Continuous (fun p : ℝ × E × E => B.twist δ p.1 p.2.1 p.2.2) := by
  have hx : Continuous (fun p : ℝ × E × E => p.2.1) := continuous_snd.fst
  have hy : Continuous (fun p : ℝ × E × E => p.2.2) := continuous_snd.snd
  have hr := B.continuous_rotation.comp ((continuous_fst.div_const δ).prodMk hx)
  exact ((hx.inner hy).const_mul (1 - δ)).add ((hr.inner hy).const_mul δ)

private theorem hasDerivAt_rotation_inner (δ u : ℝ) (x y : E) :
    HasDerivAt (fun t => ⟪B.rotation (t / δ) x, y⟫_ℝ)
      (δ⁻¹ * ⟪B.op (B.rotation (u / δ) x), y⟫_ℝ) u := by
  have hr := (B.hasDerivAt_rotation (u / δ) x).scomp u ((hasDerivAt_id' u).div_const δ)
  simpa only [Function.comp_def, one_div, inner_zero_right, zero_add, real_inner_smul_left]
    using HasDerivAt.inner ℝ hr (hasDerivAt_const u y)

variable {δ : ℝ}

theorem hasDerivAt_twist (hδ : 0 < δ) (u : ℝ) (x y : E) :
    HasDerivAt (fun t => B.twist δ t x y) ⟪B.rotation (u / δ) (B.op x), y⟫_ℝ u := by
  refine (((B.hasDerivAt_rotation_inner δ u x y).const_mul δ).const_add
    ((1 - δ) * ⟪x, y⟫_ℝ)).congr_deriv ?_
  rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul, B.op_rotation]

theorem deriv_twist (hδ : 0 < δ) (u : ℝ) (x y : E) :
    deriv (fun t => B.twist δ t x y) u = ⟪B.rotation (u / δ) (B.op x), y⟫_ℝ :=
  (B.hasDerivAt_twist hδ u x y).deriv

theorem hasDerivAt_deriv_twist (hδ : 0 < δ) (u : ℝ) (x y : E) :
    HasDerivAt (deriv (fun t => B.twist δ t x y))
      (-(δ⁻¹ * ⟪B.rotation (u / δ) (B.op x), B.op y⟫_ℝ)) u := by
  rw [show deriv (fun t => B.twist δ t x y) = (fun t => ⟪B.rotation (t / δ) (B.op x), y⟫_ℝ)
    from funext fun t => B.deriv_twist hδ t x y]
  refine (B.hasDerivAt_rotation_inner δ u (B.op x) y).congr_deriv ?_
  rw [B.skew, mul_neg]

theorem hasDerivAt_twist_first (hδ : 0 < δ) (u : ℝ) (x y : E) :
    HasDerivAt (fun t => ⟪B.rotation (t / δ) (B.op x), y⟫_ℝ)
      (-(δ⁻¹ * ⟪B.rotation (u / δ) (B.op x), B.op y⟫_ℝ)) u := by
  simp_rw [← B.deriv_twist hδ _ x y]
  exact B.hasDerivAt_deriv_twist hδ u x y

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Generator
