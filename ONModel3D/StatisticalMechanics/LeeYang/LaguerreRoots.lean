module

public import ONModel3D.StatisticalMechanics.LeeYang.Orthogonal
public import ONModel3D.StatisticalMechanics.LeeYang.PositiveRoots
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Orthogonality and positive zeros of the single-site polynomial in
continuity/cone-source.md, lines 48–67, equation (4). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MeasureTheory Polynomial Set

variable {ν : ℝ} {m : ℕ}

theorem integral_eq_zero_of_pow {g : ℝ → ℝ}
    (hi : ∀ k < m, IntegrableOn (fun x => g x * x^k) (Ioi 0))
    (ho : ∀ k < m, (∫ x in Ioi (0 : ℝ), g x * x^k) = 0)
    {Q : ℝ[X]} (hd : Q.natDegree < m) :
    (∫ x in Ioi (0 : ℝ), g x * Q.eval x) = 0 := by
  simp only [eval_eq_sum_range' hd, Finset.mul_sum, mul_left_comm (g _) (Q.coeff _)]
  rw [integral_finsetSum _ (fun k hk => (hi k (Finset.mem_range.mp hk)).const_mul (Q.coeff k))]
  exact Finset.sum_eq_zero fun k hk => by
    rw [integral_const_mul, ho k (Finset.mem_range.mp hk), mul_zero]

theorem laguerre_simple_roots_of_pow (hν : 0 < ν) (m : ℕ)
    (ho : ∀ k < m, (∫ x in Ioi (0 : ℝ), gammaWeight ν x * (laguerre ν m).eval x * x^k) = 0) :
    (laguerre ν m).Splits ∧ (laguerre ν m).roots.Nodup ∧
      ∀ x ∈ (laguerre ν m).roots, 0 < x := by
  have hp : laguerre ν m ≠ 0 := by
    intro hz
    simpa [hz] using laguerre_zero ν m
  have hi (Q : ℝ[X]) :
      IntegrableOn (fun x => gammaWeight ν x * (laguerre ν m).eval x * Q.eval x) (Ioi 0) := by
    simpa only [eval_mul, mul_assoc] using integrableOn_gammaWeight_mul hν (laguerre ν m * Q)
  refine positive_simple_roots_of_orthogonal (gammaWeight_pos ν) hp (fun Q _ => hi Q)
    (fun Q hd => ?_)
  rw [laguerre_degree hν] at hd
  refine integral_eq_zero_of_pow (fun k _ => ?_) ho hd
  simpa only [eval_pow, eval_X] using hi (X^k)

theorem laguerre_roots (hν : 0 < ν) (m : ℕ) :
    (laguerre ν m).Splits ∧ ∀ x ∈ (laguerre ν m).roots, 0 < x := by
  obtain ⟨hs, _, hpos⟩ := laguerre_simple_roots_of_pow hν m
    (fun _ hk => integral_laguerre_pow hν hk)
  exact ⟨hs, hpos⟩

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
