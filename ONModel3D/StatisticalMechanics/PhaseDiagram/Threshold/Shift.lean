module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Binomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absolute convergence and regrouping by total degree of the
translated radial series. See continuity/star.md, lines 24–28. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

private theorem norm_term_le {n : ℕ} (hn : 0 < n) (t : ℝ) (j : ℕ) :
    ‖coeff n j * t^j‖ ≤ |t|^j / (j.factorial : ℝ) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (coeff_pos hn j), abs_pow]
  exact (mul_le_mul_of_nonneg_right (coeff_le hn j) (by positivity : 0 ≤ |t|^j)).trans_eq
    (by ring)

theorem shifted_series {n : ℕ} (hn : 0 < n) (t u : ℝ) :
    HasSum (fun j : ℕ => coeff n j * u^j * part (n+2*j) t) (part n (t+u)) := by
  let f (p : ℕ × ℕ) :=
    coeff n p.1 * u^p.1 * (coeff (n+2*p.1) p.2 * t^p.2)
  have hs : Summable f := by
    refine .of_norm_bounded ((Real.summable_pow_div_factorial |u|).mul_of_nonneg
      (Real.summable_pow_div_factorial |t|) (fun _ => by positivity)
      (fun _ => by positivity)) ?_
    rintro ⟨j,k⟩
    dsimp only [f]
    rw [norm_mul]
    exact mul_le_mul (norm_term_le hn u j) (norm_term_le (by omega) t k)
      (norm_nonneg _) (by positivity)
  have hsum : HasSum f (part n (t+u)) := by
    let e : (Σ m : ℕ, ↥(Finset.antidiagonal m)) ≃ ℕ × ℕ :=
      Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
    refine e.hasSum_iff.mp ((coeff_summable hn (t+u)).hasSum.sigma_of_hasSum
      (fun m => ?_) (e.summable_iff.mpr hs))
    change HasSum (fun p : ↥(Finset.antidiagonal m) => f p.val) (coeff n m * (t+u)^m)
    rw [← sum_diagonal hn, ← Finset.sum_finset_coe]
    exact hasSum_fintype _
  exact hsum.prod_fiberwise fun j =>
    (coeff_summable (n := n+2*j) (by omega) t).hasSum.mul_left (coeff n j * u^j)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
