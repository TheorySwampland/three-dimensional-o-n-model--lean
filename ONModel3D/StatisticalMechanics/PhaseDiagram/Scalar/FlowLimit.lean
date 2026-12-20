module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.FlowMean

/-! Sum the charges on the scales reaching each edge and send the last
dyadic mean to zero, continuity/scalar-variance/signal.md, lines 63–80. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology

namespace Flow

private theorem rate_sum (d : ℝ) (hd : 0 ≤ d) (l : ℕ) :
    (∑ n ∈ Finset.range l, if d ≤ 2 * (2:ℝ)^n then 3 / ((2:ℝ)^n)^2 else 0) ≤
      36 / (1+d)^2 := by
  let P (n : ℕ) := min (36 / (1+d)^2) (4 / ((2:ℝ)^n)^2)
  have hp (n : ℕ) : 0 ≤ P n := by unfold P; positivity
  have hstep (n : ℕ) :
      (if d ≤ 2 * (2:ℝ)^n then 3 / ((2:ℝ)^n)^2 else 0) ≤ P n - P (n+1) := by
    have he : 4 / ((2:ℝ)^(n+1))^2 = 1 / ((2:ℝ)^n)^2 := by
      rw [pow_succ]
      field_simp
      ring
    unfold P
    rw [he]
    split
    next ha =>
      have h1 : 1 + d ≤ 3 * (2:ℝ)^n := by
        linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]
      have h2 : 4 / ((2:ℝ)^n)^2 ≤ 36 / (1+d)^2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [pow_le_pow_left₀ (by positivity) h1 2]
      rw [min_eq_right h2]
      refine le_sub_iff_add_le.mpr ((add_le_add le_rfl (min_le_right _ _)).trans_eq ?_)
      ring
    next =>
      exact sub_nonneg.mpr (min_le_min_left _ (div_le_div_of_nonneg_right
        (by norm_num) (sq_nonneg _)))
  refine (Finset.sum_le_sum (s := Finset.range l) fun n _ => hstep n).trans ?_
  rw [Finset.sum_range_sub' P]
  exact (sub_le_self _ (hp l)).trans (min_le_left _ _)

private theorem charge_sum (g : Site →₀ ℝ) (x : Site) (S : Finset Site) (l : ℕ) :
    (∑ n ∈ Finset.range l, 3 / ((2:ℝ)^n)^2 * charge g S x n) ≤
      36 * ∑ z ∈ S, ∑ d : Fin 3, |g z - g (z + Pi.single d 1)| / (1 + dist x z)^2 := by
  simp only [charge, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  have h := mul_le_mul_of_nonneg_right (rate_sum (dist x z) dist_nonneg l)
    (gradient_nonneg g z)
  simp only [Finset.sum_mul, ite_mul, zero_mul] at h
  refine h.trans_eq ?_
  rw [← Finset.mul_sum, ← Finset.sum_div, gradient]
  ring

end Flow

theorem exists_flow_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Site →₀ ℝ) (x : Site) (S : Finset Site),
      (∀ z : Site, ∀ d : Fin 3, g z ≠ g (z + Pi.single d 1) → z ∈ S) →
      |g x| ≤ C * ∑ z ∈ S, ∑ d : Fin 3, |g z - g (z + Pi.single d 1)| / (1 + dist x z)^2 := by
  refine ⟨36, by norm_num, ?_⟩
  intro g x S hs
  have ht := ((Flow.tendsto_mean g x).const_sub (g x)).abs
  rw [sub_zero] at ht
  refine le_of_tendsto ht (Eventually.of_forall fun l => ?_)
  change |g x - Flow.mean g l x| ≤ _
  rw [← Flow.mean_zero g x, ← Finset.sum_range_sub' (fun n => Flow.mean g n x) l]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun n _ => Flow.mean_step hs x n).trans (Flow.charge_sum g x S l))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
