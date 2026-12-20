module

public import ONModel3D.StatisticalMechanics.LeeYang.Line
import Mathlib.Algebra.MvPolynomial.Funext

/-! The homogeneous components at a base point give all coefficients
of each parallel restriction, continuity/cone-heat.md, lines 45–47,
58–70 and 121–124. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MvPolynomial

variable {ι : Type*}

def translated (P : MvPolynomial ι ℝ) (a : ι → ℝ) : MvPolynomial ι ℝ :=
  aeval (fun i => C (a i) + X i) P

def part (P : MvPolynomial ι ℝ) (a : ι → ℝ) (k : ℕ) : MvPolynomial ι ℝ :=
  homogeneousComponent k (translated P a)

theorem eval_translated (P : MvPolynomial ι ℝ) (a v : ι → ℝ) :
    eval v (translated P a) = eval (a + v) P := by
  have h : (eval v).comp (algebraMap ℝ (MvPolynomial ι ℝ)) = RingHom.id ℝ := by
    ext r
    simp [algebraMap_eq]
  rw [translated, map_aeval, h]
  simp only [map_add, eval_C, eval_X]
  rfl

theorem part_homogeneous (P : MvPolynomial ι ℝ) (a : ι → ℝ) (k : ℕ) :
    (part P a k).IsHomogeneous k :=
  homogeneousComponent_isHomogeneous _ _

theorem line_part_sum (P : MvPolynomial ι ℝ) (a v : ι → ℝ) :
    affineLineRestriction a v P = ∑ k ∈ Finset.range ((translated P a).totalDegree + 1),
      Polynomial.C (eval v (part P a k)) * Polynomial.X ^ k := by
  apply Polynomial.funext
  intro t
  have he := congrArg (eval (t • v)) (sum_homogeneousComponent (translated P a))
  rw [map_sum] at he
  rw [line_eval, ← eval_translated, ← he, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  exact (part_homogeneous P a k).eval_smul t v

theorem eval_part (P : MvPolynomial ι ℝ) (a : ι → ℝ) (k : ℕ) (v : ι → ℝ) :
    eval v (part P a k) = (affineLineRestriction a v P).coeff k := by
  rw [line_part_sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split
  · rfl
  · next h =>
      rw [part, homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem part_zero_of_dvd {P : MvPolynomial ι ℝ} {a : ι → ℝ} {k l : ℕ}
    (h : ∀ v, Polynomial.X ^ k ∣ affineLineRestriction a v P) (hl : l < k) :
    part P a l = 0 := by
  apply MvPolynomial.funext
  intro v
  rw [eval_part, map_zero]
  exact Polynomial.X_pow_dvd_iff.mp (h v) l hl

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
