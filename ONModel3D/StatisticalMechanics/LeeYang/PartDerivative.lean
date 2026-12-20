module

public import ONModel3D.StatisticalMechanics.LeeYang.Leading

/-! Directional derivatives lower the order of each homogeneous
component by one, continuity/cone-heat.md, lines 45–47, 58–70 and 121–124. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MvPolynomial

variable {ι : Type*}

theorem homogeneousComponent_pderiv (P : MvPolynomial ι ℝ) (i : ι) (k : ℕ) :
    homogeneousComponent k (pderiv i P) = pderiv i (homogeneousComponent (k+1) P) := by
  ext1 m
  simp only [coeff_homogeneousComponent, coeff_pderiv, map_add, Finsupp.degree_single,
    Nat.add_right_cancel_iff, ite_mul, zero_mul]

variable [Fintype ι]

theorem translated_dir (P : MvPolynomial ι ℝ) (a v : ι → ℝ) :
    translated (dir v P) a = dir v (translated P a) := by
  unfold translated
  induction P using MvPolynomial.induction_on with
  | C r => simp only [dir_C, map_zero, aeval_C, algebraMap_eq]
  | add P Q hP hQ => rw [dir_add, map_add, map_add, dir_add, hP, hQ]
  | mul_X P i hP =>
    rw [dir_mul, dir_X, map_add, map_mul, map_mul, map_mul, dir_mul, hP]
    simp only [aeval_X, aeval_C, algebraMap_eq, dir_add, dir_C, dir_X, zero_add]

theorem part_dir (P : MvPolynomial ι ℝ) (a v : ι → ℝ) (k : ℕ) :
    part (dir v P) a k = dir v (part P a (k+1)) := by
  rw [part, translated_dir, part]
  simp only [dir, map_sum, homogeneousComponent_C_mul, homogeneousComponent_pderiv]

theorem coeff_dir_dir_line (P : MvPolynomial ι ℝ) (a v e : ι → ℝ) (k : ℕ) :
    (affineLineRestriction a e (dir v (dir v P))).coeff k =
      eval e (dir v (dir v (part P a (k+2)))) := by
  rw [← eval_part, part_dir, part_dir]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
