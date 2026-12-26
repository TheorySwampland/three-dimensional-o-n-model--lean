module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Run

/-! Summation over the layers of a mixed difference, slow/fine.md (7).
The terminal term and each error are charged at the budget of their own layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice

open MeasureTheory Finset Cumulant

variable {ι Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [DecidableEq ι]
  [Fintype ι] [IsProbabilityMeasure μ] {W : Choice ι Ω μ} {s₀ : State ι}
  {H : ℕ → Finset ι} {A : ℕ → ℝ} {a : ι → ℝ} {D₀ : Dress ι Ω Unit}

theorem Run.telescope_test (r : W.Run s₀ H A a) {Z : Ω → ℝ} (hZ : W.Probes Z) (V₀ : W.Ready (H 0) (A 0) 0 0 0 s₀ D₀)
    {E : ℕ → ℝ} {X : ℝ} (hX : 0 ≤ X) (hE : ∀ t < W.base.last, 0 ≤ E t)
    (last : ∀ s, Reach W.base.frame 0 W.base.last s₀ W.base.last s →
      W.base.unit ^ W.base.label * (A W.base.last * W.base.weight s) ≤ X)
    (err : ∀ t < W.base.last, ∀ s, Reach W.base.frame 0 W.base.last s₀ t s →
      W.cost (H t) (A t) (t+1) (W.base.weight s) ≤ E t) :
    |W.assess Z (H 0) s₀ D₀| ≤ branch s₀ *
      (X + ∑ t ∈ Ico 0 W.base.last, 2 * W.base.label * E t) := by
  let R (t : ℕ) := X + ∑ k ∈ Ico t W.base.last, 2 * W.base.label * E k
  have hr (t : ℕ) : 0 ≤ R t := add_nonneg hX (sum_nonneg fun k hk =>
    mul_nonneg (by positivity) (hE k (mem_Ico.mp hk).2))
  suffices h : ∀ t ≤ W.base.last, ∀ s D, Reach W.base.frame 0 W.base.last s₀ t s →
      W.Ready (H t) (A t) t 0 0 s D → |W.assess Z (H t) s D| ≤ branch s * R t from
    h 0 (Nat.zero_le _) _ _ .start V₀
  intro t ht
  induction ht using Nat.decreasingInduction with
  | self =>
    intro s D hs V
    rw [r.end_empty] at V ⊢
    have hb : (1:ℝ) ≤ branch s := by exact_mod_cast branch_pos s
    simp only [R, Ico_self, sum_empty, add_zero]
    exact (V.end_test r.good hZ).trans ((last _ hs).trans (le_mul_of_one_le_left hX hb))
  | of_succ t ht ih =>
    have he : R t = R (t+1) + 2 * W.base.label * E t := by
      unfold R
      rw [sum_eq_sum_Ico_succ_bot ht]
      ring
    rw [he]
    exact r.advance_test hZ ht (hE _ ht) (hr _) (err _ ht) ih

theorem Run.telescope (r : W.Run s₀ H A a) (V₀ : W.Ready (H 0) (A 0) 0 0 0 s₀ D₀)
    {E : ℕ → ℝ} {X : ℝ} (hX : 0 ≤ X) (hE : ∀ t < W.base.last, 0 ≤ E t)
    (last : ∀ s, Reach W.base.frame 0 W.base.last s₀ W.base.last s →
      W.base.unit ^ W.base.label * (A W.base.last * W.base.weight s) ≤ X)
    (err : ∀ t < W.base.last, ∀ s, Reach W.base.frame 0 W.base.last s₀ t s →
      W.cost (H t) (A t) (t+1) (W.base.weight s) ≤ E t) :
    |W.total (H 0) s₀ D₀| ≤ branch s₀ *
      (X + ∑ t ∈ Ico 0 W.base.last, 2 * W.base.label * E t) :=
  r.telescope_test (own r.good) V₀ hX hE last err

/-- A weight bound that has already paid for the unjoined choices. -/
theorem Run.bound_test (r : W.Run s₀ H A a) {Z : Ω → ℝ} (hZ : W.Probes Z) (V₀ : W.Ready (H 0) (A 0) 0 0 0 s₀ D₀)
    (M : ℕ → ℝ) (hm : ∀ t ≤ W.base.last, 0 ≤ M t)
    (hw : ∀ t s, Reach W.base.frame 0 W.base.last s₀ t s →
      2 ^ #(H t) * (A t * W.base.weight s) ≤ M t) :
    |W.assess Z (H 0) s₀ D₀| ≤ branch s₀ * (W.base.unit ^ W.base.label *
      (M W.base.last + ∑ t ∈ Ico 0 W.base.last, 2 * W.base.label * (W.base.drift (t+1) * M t))) := by
  have hu : 0 < W.base.unit := one_pos.trans_le (r.good ∅).unit_one
  let E (t : ℕ) := W.base.drift (t+1) * (W.base.unit ^ W.base.label * M t)
  have hd (t) : 0 ≤ W.base.drift (t+1) := Tower.drift_nonneg (r.good ∅) (t+1)
  have hE (t) (ht : t < W.base.last) : 0 ≤ E t :=
    mul_nonneg (hd t) (mul_nonneg (by positivity) (hm t ht.le))
  rw [mul_add (W.base.unit ^ _), mul_sum, sum_congr rfl fun t _ =>
    show W.base.unit ^ W.base.label * (2 * W.base.label * (W.base.drift (t+1) * M t)) =
      2 * W.base.label * E t by unfold E; ring]
  refine r.telescope_test hZ V₀ (mul_nonneg (by positivity) (hm _ le_rfl)) hE (fun s hs => ?_) ?_
  · have h := hw _ _ hs
    rw [r.end_empty, card_empty, pow_zero, one_mul] at h
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · intro t _ s hs
    simp only [cost, Tower.error, Fintype.sum_unique, abs_one, one_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hw t s hs) (pow_nonneg hu.le W.base.label)) (hd t))
    ring

theorem Run.bound (r : W.Run s₀ H A a) (V₀ : W.Ready (H 0) (A 0) 0 0 0 s₀ D₀)
    (M : ℕ → ℝ) (hm : ∀ t ≤ W.base.last, 0 ≤ M t)
    (hw : ∀ t s, Reach W.base.frame 0 W.base.last s₀ t s →
      2 ^ #(H t) * (A t * W.base.weight s) ≤ M t) :
    |W.total (H 0) s₀ D₀| ≤ branch s₀ * (W.base.unit ^ W.base.label *
      (M W.base.last + ∑ t ∈ Ico 0 W.base.last, 2 * W.base.label * (W.base.drift (t+1) * M t))) :=
  r.bound_test (own r.good) V₀ M hm hw

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice
end
