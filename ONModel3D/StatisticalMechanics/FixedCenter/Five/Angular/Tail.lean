module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Subset

/-! The high-count estimate for any fixed table and imaginary shift.
The doubled shift is the only dependence on the tilted law in the bound,
centerstep/transfer.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

open Finset
open Moderate.Exchange (tableGain tableGain_le)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {D τ K : ℝ} {w : V → ℝ}

theorem visits_le_tail (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V) (hK : 0 ≤ K) :
    visits u v J t w i ≤ K + tail u v J t w i K := by
  have hs := ((hasSum_mass h t hw).mul_right K).add (mass_tail h t w i K)
  rw [one_mul] at hs
  refine hasSum_le (fun m => ?_) (mass_visits h t w i) hs
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg h t hw m)
  unfold excess
  split
  · exact le_add_of_nonneg_left hK
  · rename_i hx
    rw [add_zero]
    exact le_of_not_gt hx

theorem tail_cost (h : Network u v J D) (t : E → ℝ) (hw : w ∈ Set.Icc 0 1) (K : ℝ) :
    2 * ∑ i, tail u v J t w i K ≤ tableGain u v J (fun e => 2 * t e) w +
      Real.exp (price D 3) * Fintype.card V * Real.exp (-K) := by
  have hf : HasSum (fun m => term u v J t w m * ∑ i, excess K (count u v m i))
      ((∑ i, tail u v J t w i K) * Z u v J t w) := by
    simp only [mul_sum, sum_mul]
    exact hasSum_sum (fun i _ => hasSum_excess h t w i K)
  have hg := hasSum_sum (s := (univ : Finset V).powerset)
    (f := fun S m => Real.exp (-K) ^ S.card * term u v J 0 (rescale w (boost S)) m)
    (a := fun S => Real.exp (-K) ^ S.card * Z u v J 0 (rescale w (boost S)))
    (fun S _ => (hasSum_term u v J 0 (rescale_nonneg hw.1 (boost S))).mul_left _)
  exact test h t hw.1 hf (term_high_le h hw.1 K) hg (Z_subset_le h hw K)

theorem tail_bound (D : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J : E → ℝ},
      Network u v J D → ∀ (t : E → ℝ) {w : V → ℝ}, w ∈ Set.Icc 0 1 → ∀ K : ℝ,
        ∑ i, tail u v J t w i K ≤
          tableGain u v J (fun e => 2 * t e) w + C * Fintype.card V * Real.exp (-K) := by
  refine ⟨Real.exp (price D 3), Real.exp_pos _, ?_⟩
  intro V E _ _ _ u v J h t w hw K
  exact (le_mul_of_one_le_left (sum_nonneg fun i _ => tail_nonneg h t hw.1 i K)
    (by norm_num : (1 : ℝ) ≤ 2)).trans (tail_cost h t hw K)

/-- Uniform small-shift estimate on the full unit box. -/
theorem tail_small (h : Network u v J D) (hτ : τ ≤ 1 / 2) (ht : ∀ e, |t e| ≤ τ)
    (hw : w ∈ Set.Icc 0 1) (K : ℝ) :
    ∑ i, tail u v J t w i K ≤
      (4 * D * τ ^ 2 + Real.exp (price D 3) * Real.exp (-K)) * Fintype.card V := by
  have hg := tableGain_le h.strength h.degree (by linarith : 2 * τ ≤ 1)
    (t := fun e => 2 * t e) (fun e => by
      rw [abs_mul, abs_of_pos zero_lt_two]
      exact mul_le_mul_of_nonneg_left (ht e) zero_le_two)
    (x := w) (fun i => hw.2 i)
  have hn : 0 ≤ ∑ i, tail u v J t w i K := sum_nonneg fun i _ => tail_nonneg h t hw.1 i K
  linarith only [hg, hn, tail_cost h t hw K]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
