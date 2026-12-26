module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Net.Result

/-! Covariance as an average of differences on two independent samples.
The Bessel conditional mean of the other bond is one-Lipschitz in the
signed flow, so no factor depending on its strength enters the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand

open PhaseDiagram Finset
open Five.Angular (Flow atom Z)
open Arrow (total net law avg mean slope scale cov part joint)
open Merge (charge flux half Orientation)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {k c : E} {n : E → ℕ}

open Arrow (moment moment_mul hasSum_law outer_sum)

variable {f g a : Flow E → ℝ}

theorem covariance_sum (hJ : ∀ e, 0 ≤ J e) (hf : moment u v J t f) (hg : moment u v J t g)
    (hm : moment u v J t (fun m => f m * g m)) :
    HasSum (fun z : Arrow.Pair E => law u v J t z.1 * law u v J t z.2 *
      ((f z.1 - f z.2) * (g z.1 - g z.2))) (2 * cov u v J t f g) := by
  have hp := hasSum_law u v hJ t
  have h := ((outer_sum hm.hasSum hp).add (outer_sum hp hm.hasSum)).sub
    ((outer_sum hf.hasSum hg.hasSum).add (outer_sum hg.hasSum hf.hasSum))
  convert h using 1
  · funext z
    ring
  · unfold cov
    ring

theorem variance_sum (hJ : ∀ e, 0 ≤ J e) (hf : moment u v J t f)
    (hf₂ : moment u v J t (fun m => f m ^ 2)) :
    HasSum (fun z : Arrow.Pair E => law u v J t z.1 * law u v J t z.2 *
      (f z.1 - f z.2) ^ 2) (2 * cov u v J t f f) := by
  simp only [sq] at hf₂ ⊢
  exact covariance_sum hJ hf hf hf₂

private theorem product_abs {x y z : ℝ} (h : |y| ≤ |z|) :
    |2 * (x*y)| ≤ x^2 + z^2 := by
  rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
  nlinarith only [sq_nonneg (|x| - |z|), mul_le_mul_of_nonneg_left h (abs_nonneg x),
    sq_abs x, sq_abs z]

theorem covariance_le (hJ : ∀ e, 0 ≤ J e)
    (hf : moment u v J t f) (hf₂ : moment u v J t (fun m => f m ^ 2))
    (hg : moment u v J t g) (hg₂ : moment u v J t (fun m => g m ^ 2))
    (ha : moment u v J t a) (ha₂ : moment u v J t (fun m => a m ^ 2))
    (hle : ∀ m n, atom u v J t m ≠ 0 → atom u v J t n ≠ 0 → |g m - g n| ≤ |a m - a n|) :
    2 * |cov u v J t f g| ≤ cov u v J t f f + cov u v J t a a := by
  have hcov := (covariance_sum hJ hf hg (moment_mul hf₂ hg₂)).mul_left 2
  have hvar := (variance_sum hJ hf hf₂).add (variance_sum hJ ha ha₂)
  have hi := hasSum_le (f := _) (g := _) (fun z => ?_) hcov.summable.abs.hasSum hvar
  · have hh := norm_tsum_le_tsum_norm hcov.summable.norm
    rw [hcov.tsum_eq] at hh
    simp only [Real.norm_eq_abs] at hh
    have hle' := hh.trans hi
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two] at hle'
    linarith only [hle']
  · rcases z with ⟨m,n⟩
    by_cases hm : atom u v J t m = 0
    · simp [Arrow.law_eq, hm]
    by_cases hn : atom u v J t n = 0
    · simp [Arrow.law_eq, hn]
    have hmf := Arrow.law_nonneg u v hJ t m
    have hnf := Arrow.law_nonneg u v hJ t n
    rw [mul_left_comm 2, abs_mul, abs_of_nonneg (mul_nonneg hmf hnf), ← mul_add]
    exact mul_le_mul_of_nonneg_left (product_abs (hle m n hm hn)) (mul_nonneg hmf hnf)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand
end
