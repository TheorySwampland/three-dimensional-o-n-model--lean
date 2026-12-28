module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Motion
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The Gaussian score is the log likelihood derivative at one table position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory

variable {Ω I : Type*} [TopologicalSpace Ω]

namespace Motion

variable (P : Motion I Ω) {S : I × Fin 2 → Ω → ℝ}

def slope (S : I × Fin 2 → Ω → ℝ) (y : I × Fin 2 → ℝ) (i : I)
    (b : Axis) (t : ℝ) : Ω → ℝ :=
  score (P.move S i b t) (fun k a j => P.rate k a j t) y i b

theorem slope_zero (S : I × Fin 2 → Ω → ℝ) (y : I × Fin 2 → ℝ) (i : I) (b : Axis) :
    P.slope S y i b 0 = score S P.velocity y i b := by
  rw [slope, move_zero]
  rfl

theorem continuous_slope (hS : ∀ k, Continuous (S k)) (y : I × Fin 2 → ℝ)
    (i : I) (b : Axis) : Continuous (Function.uncurry (P.slope S y i b)) := by
  change Continuous fun p : ℝ × Ω => P.slope S y i b p.1 p.2
  unfold slope score
  refine continuous_finsetSum _ fun j _ => ?_
  exact (continuous_const.sub (P.continuous_move hS i b (i, j))).mul (P.continuous_rate i b j)

theorem continuous_score (hS : ∀ k, Continuous (S k)) (y : I × Fin 2 → ℝ)
    (i : I) (b : Axis) : Continuous (score S P.velocity y i b) :=
  continuous_finsetSum _ fun j _ =>
    (continuous_const.sub (hS (i, j))).mul (P.continuous_velocity i b j)

variable [Fintype I]

theorem continuous_likelihood (hS : ∀ k, Continuous (S k)) (y : I × Fin 2 → ℝ)
    (i : I) (b : Axis) :
    Continuous fun p : ℝ × Ω => likelihood (P.move S i b p.1) y p.2 :=
  ((continuous_finsetSum _ (fun k _ =>
    (continuous_const.sub (P.continuous_move hS i b k)).pow 2)).neg.div_const _).rexp

/-- Only the chosen position contributes. Both magnetic components vary. -/
theorem likelihood_derivative (S : I × Fin 2 → Ω → ℝ) (y : I × Fin 2 → ℝ)
    (i : I) (b : Axis) (t : ℝ) (ω : Ω) :
    HasDerivAt (fun r => likelihood (P.move S i b r) y ω)
      (P.slope S y i b t ω * likelihood (P.move S i b t) y ω) t := by
  classical
  have h (k : I) : HasDerivAt
      (fun r => ∑ j : Fin 2, (y (k, j) - P.move S i b r (k, j) ω) ^ 2)
      (if k = i then -2 * P.slope S y i b t ω else 0) t := by
    by_cases he : k = i
    · subst k
      rw [ite_eq_left (show i = i from rfl)]
      simp only [slope, score, move_at, Finset.mul_sum]
      refine HasDerivAt.fun_sum fun j _ => ?_
      have ht := (((P.derivative i b j t ω).const_add (S (i, j) ω)).const_sub (y (i, j))).fun_pow 2
      convert ht using 1
      norm_num
      ring
    · simp only [ite_eq_right he, move_other P S he]
      exact hasDerivAt_const _ _
  have hh := ((HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => h k)).neg.div_const 2).exp
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left, Pi.neg_apply] at hh
  simp only [likelihood, Fintype.sum_prod_type]
  convert hh using 1
  ring

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
