module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Envelope

/-! First moments, high-count tails, and the single-site marginal of the
angular flow, centerstep/slope.md. The formulas hold also on coordinate faces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {D : ℝ} {w : V → ℝ}

theorem hasSum_diff (h : Network u v J D) (t : E → ℝ) (w : V → ℝ) (i : V) :
    HasSum (diff u v J t w i) (slope u v J t w i * Z u v J t w) := by
  rw [slope, div_mul_cancel₀ _ (Z_pos h t w).ne']
  exact (summable_diff h t w i).hasSum

theorem hasSum_deriv (h : Network u v J D) (t : E → ℝ) (_hw : 0 ≤ w) (i : V) {s : ℝ}
    (_hs : 0 ≤ s) :
    let x := Function.update w i s
    HasSum (fun n : ℕ => coeff u v J t w i n * n * s ^ (n - 1))
      (slope u v J t x i * Z u v J t x) := by
  refine ((hasSum_diff h t (Function.update w i s) i).tsum_fiberwise
    (fun m => count u v m i)).congr_fun fun n => ?_
  rw [coeff, ← tsum_mul_right, ← tsum_mul_right]
  refine tsum_congr fun m => ?_
  have hn : count u v m.val i = n := m.property
  rw [diff_update, hn]

theorem hasSum_visits (h : Network u v J D) (t : E → ℝ) (w : V → ℝ) (i : V) :
    HasSum (fun m => term u v J t w m * count u v m i)
      (visits u v J t w i * Z u v J t w) := by
  rw [visits, mul_assoc]
  exact ((hasSum_diff h t w i).mul_left (w i)).congr_fun fun m => (mul_diff _ _ _ _ _ _ m).symm

theorem hasSum_count (h : Network u v J D) (t : E → ℝ) (w : V → ℝ) (i : V) :
    HasSum (fun n : ℕ => coeff u v J t w i n * w i ^ n * n)
      (visits u v J t w i * Z u v J t w) := by
  refine ((hasSum_visits h t w i).tsum_fiberwise
    (fun m => count u v m i)).congr_fun fun n => ?_
  rw [coeff, ← tsum_mul_right, ← tsum_mul_right]
  refine tsum_congr fun m => ?_
  have hn : count u v m.val i = n := m.property
  rw [term_eq _ _ _ _ _ i, hn]

def excess (K : ℝ) (n : ℕ) : ℝ := if K < n then n else 0

theorem excess_nonneg (K : ℝ) (n : ℕ) : 0 ≤ excess K n := by
  unfold excess
  split <;> positivity

theorem hasSum_excess (h : Network u v J D) (t : E → ℝ) (w : V → ℝ) (i : V) (K : ℝ) :
    HasSum (fun m => term u v J t w m * excess K (count u v m i))
      (tail u v J t w i K * Z u v J t w) := by
  let f (m : Flow E) := term u v J t w m * excess K (count u v m i)
  have hf : Summable f := by
    have hi := (hasSum_visits h t w i).summable.indicator {m | K < count u v m i}
    refine hi.congr fun m => ?_
    simp only [Set.indicator, Set.mem_ofPred_eq, f, excess, mul_ite, mul_zero]
  rw [tail, div_mul_cancel₀ _ (Z_pos h t w).ne']
  refine hf.hasSum_iff.mpr ?_
  rw [← (hf.hasSum.tsum_fiberwise (fun m => count u v m i)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [show (if K < n then coeff u v J t w i n * w i ^ n * n else 0) =
      coeff u v J t w i n * w i ^ n * excess K n by rw [excess, mul_ite, mul_zero],
    coeff, ← tsum_mul_right, ← tsum_mul_right]
  refine tsum_congr fun m => ?_
  have hn : count u v m.val i = n := m.property
  dsimp only [f]
  rw [term_eq _ _ _ _ _ i, hn]

theorem visits_nonneg (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V) :
    0 ≤ visits u v J t w i := mul_nonneg (hw _) (slope_nonneg h t hw _)

theorem tail_nonneg (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V) (K : ℝ) :
    0 ≤ tail u v J t w i K := by
  refine div_nonneg (tsum_nonneg fun n => ?_) (Z_pos h _ _).le
  split
  · exact mul_nonneg (mul_nonneg (coeff_nonneg h _ hw _ _) (pow_nonneg (hw _) _))
      (Nat.cast_nonneg _)
  · exact le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
