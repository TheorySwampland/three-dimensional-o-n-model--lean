module

public import ONModel3D.StatisticalMechanics.Prism.OddSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-! Convergence of the truncated odd transforms in prism/sampling.md,
lines 64–70. The bound on the coefficients is only needed below the cutoff. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter
open scoped Topology

variable {u : ℕ → ℕ → ℂ} {a : ℕ → ℂ} {m : ℕ → ℕ} {C R : ℝ}

theorem norm_odd_limit_le (hm : Tendsto m atTop atTop)
    (ht : ∀ k, Tendsto (fun n => u n k) atTop (𝓝 (a k)))
    (hb : ∀ᶠ n in atTop, ∀ k < m n, ‖u n k‖ ≤ C * R^(2*k+1)) (k : ℕ) :
    ‖a k‖ ≤ C * R^(2*k+1) := by
  refine le_of_tendsto (ht k).norm ?_
  filter_upwards [hb, hm.eventually (eventually_gt_atTop k)] with n hn hk
  exact hn k hk

theorem tendsto_odd_partial (hC : 0 ≤ C) (hR : 0 ≤ R) (hm : Tendsto m atTop atTop)
    (ht : ∀ k, Tendsto (fun n => u n k) atTop (𝓝 (a k)))
    (hb : ∀ᶠ n in atTop, ∀ k < m n, ‖u n k‖ ≤ C * R^(2*k+1)) (z : ℂ) :
    Tendsto (fun n => ∑ k ∈ Finset.range (m n),
      (-1 : ℂ)^k * z^(2*k+1) / ((2*k+1).factorial : ℂ) * u n k)
      atTop (𝓝 (oddSeries a z)) := by
  let p (k : ℕ) := (-1 : ℂ)^k * z^(2*k+1) / ((2*k+1).factorial : ℂ)
  let b (k : ℕ) : ℂ := ↑(C * R^(2*k+1))
  have hbe (k : ℕ) : ‖b k‖ = C * R^(2*k+1) :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (by positivity))
  have hs : Summable (fun k => ‖p k * b k‖) :=
    (summable_oddSeries (a := b) hC hR (fun k => (hbe k).le) z).norm
  let f (n k : ℕ) := if k < m n then p k * u n k else 0
  have hl : Tendsto (fun n => ∑' k, f n k) atTop (𝓝 (oddSeries a z)) := by
    refine tendsto_tsum_of_dominated_convergence (f := f) (g := fun k => p k * a k) hs ?_ ?_
    · intro k
      refine ((ht k).const_mul (p k)).congr' ?_
      filter_upwards [hm.eventually (eventually_gt_atTop k)] with n hn
      exact (ite_eq_left hn).symm
    · filter_upwards [hb] with n hn k
      by_cases hk : k < m n
      · simp only [f, ite_eq_left hk, norm_mul, hbe]
        exact mul_le_mul_of_nonneg_left (hn k hk) (norm_nonneg _)
      · simp only [f, ite_eq_right hk, norm_zero]
        exact norm_nonneg _
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  refine (tsum_eq_sum (f := f n) (s := Finset.range (m n)) ?_).trans ?_
  · exact fun k hk => ite_eq_right (mt Finset.mem_range.mpr hk)
  · exact Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
