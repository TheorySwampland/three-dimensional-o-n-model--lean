module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Score
import Mathlib.Tactic

/-! Testing in one direction up to the first absolute threshold crossing.
The test observes only the clipped path at the current left endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh

open MeasureTheory ProbabilityTheory

open Finset
variable {ι : Type} {m : ℕ} {Δ b r : ℝ}

theorem first_hit {W : Sample m ι} {i : ι} (h : r ≤ maximum W i) :
    ∃ k : Fin (m+1), r ≤ |X W k.val i| ∧ ∀ l : Fin (m+1), l < k → |X W l.val i| < r := by
  let U := univ.filter fun l : Fin (m+1) => r ≤ |X W l.val i|
  obtain ⟨l,hl,hl'⟩ := (Finset.le_sup'_iff _).mp h
  have hu : U.Nonempty := ⟨l,mem_filter.mpr ⟨hl,hl'⟩⟩
  refine ⟨U.min' hu, (mem_filter.mp (U.min'_mem hu)).2, fun j hj => ?_⟩
  exact lt_of_not_ge fun he => (U.min'_le j (mem_filter.mpr ⟨mem_univ j,he⟩)).not_gt hj

variable [Fintype ι] [DecidableEq ι]

def stake (i : ι) (r t : ℝ) (_j : Fin m) (y : Path m ι) : State ι :=
  if ∀ k, |y (k,i)| < r then Pi.single i t else 0

omit [Fintype ι] in
theorem measurable_stake (i : ι) (r t : ℝ) (j : Fin m) :
    Measurable (stake i r t j) := by
  apply Measurable.ite _ measurable_const measurable_const
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k =>
    measurableSet_lt (continuous_abs.measurable.comp (measurable_pi_apply (k,i))) measurable_const

theorem stake_score (W : Sample m ι) (i : ι) (j : Fin m) (t : ℝ) {k : Fin (m+1)}
    (hk : r ≤ |X W k.val i|) (hl : ∀ l : Fin (m+1), l < k → |X W l.val i| < r) :
    score Δ (stake i r t j (watch false j W)) (innovation false j W) =
      if j.val < k.val then t * W j i - Δ/2*t^2 else 0 := by
  have he : (∀ l, |watch false j W (l,i)| < r) ↔ j.val < k.val := by
    constructor
    · intro hh
      by_contra! h
      have hs : clock false j k = k := min_eq_left (show k ≤ j.castSucc from h)
      have := hh k
      simp only [watch,hs] at this
      exact hk.not_gt this
    intro h l
    exact hl (clock false j l) ((min_le_right l j.castSucc).trans_lt h)
  unfold stake
  simp only [he]
  by_cases h : j.val < k.val
  · rw [ite_eq_left h,ite_eq_left h,score,sum_eq_single i]
    · simp [innovation]
    · exact fun l _ hl => by simp [Pi.single_eq_of_ne hl]
    simp
  simp [h,score]

theorem total_at_hit (W : Sample m ι) (i : ι) (t : ℝ) {k : Fin (m+1)}
    (hk : r ≤ |X W k.val i|) (hl : ∀ l : Fin (m+1), l < k → |X W l.val i| < r) :
    total false Δ (stake i r t) univ W = t * X W k.val i - k.val*(Δ/2*t^2) := by
  simp only [total,fun j => stake_score (Δ := Δ) W i j t hk hl,← sum_filter,sum_sub_distrib,
    ← Finset.mul_sum,sum_const,nsmul_eq_mul,Fin.card_filter_val_lt,
    min_eq_right (Nat.le_of_lt_succ k.isLt),X_apply]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh
end
