module

public import ONModel3D.StatisticalMechanics.LeeYang.Line

/-! Euler identities, linearity in the direction and commutation of
directional derivatives, continuity/cone-heat.md, lines 60–70. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MvPolynomial

variable {ι : Type*} [Fintype ι] {P : MvPolynomial ι ℝ} {d : ℕ}

theorem eval_dir_self (hP : P.IsHomogeneous d) (e : ι → ℝ) :
    eval e (dir e P) = (d : ℝ) * eval e P := by
  simpa only [dir, map_sum, map_mul, eval_C, eval_X, nsmul_eq_mul, map_natCast] using
    congrArg (eval e) hP.sum_X_mul_pderiv

theorem eval_dir_dir_self (hd : 0 < d) (hP : P.IsHomogeneous d) (e : ι → ℝ) :
    eval e (dir e (dir e P)) = (d : ℝ) * ((d : ℝ)-1) * eval e P := by
  rw [eval_dir_self (dir_homogeneous e hP), eval_dir_self hP, Nat.cast_sub hd, Nat.cast_one,
    mul_left_comm, mul_assoc]

theorem dir_combination {E : Type*} [Fintype E] (w : E → ℝ) (v : E → ι → ℝ)
    (P : MvPolynomial ι ℝ) :
    dir (∑ i, w i • v i) P = ∑ i, C (w i) * dir (v i) P := by
  simp only [dir, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem dir_comm (x y : ι → ℝ) (P : MvPolynomial ι ℝ) :
    dir x (dir y P) = dir y (dir x P) := by
  simp only [dir, map_sum, pderiv_C_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_comm i j, mul_left_comm]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
