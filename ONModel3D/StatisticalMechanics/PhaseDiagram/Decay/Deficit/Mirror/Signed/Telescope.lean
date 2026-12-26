module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed.Branch

/-! Summation of the signed merging errors. The terminal estimate can use all the cancellations in the parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed

open Finset

open MeasureTheory Cumulant

variable {ι Ω 𝒰 : Type} [MeasurableSpace Ω] {μ : Measure Ω}

variable [DecidableEq ι] {S : Batch ι Ω 𝒰 μ} {A : ℝ} {j e e' : ℕ} {s : State ι}
  {D : Dress ι Ω Unit} {C : Finset (Option ι)} {f g i : ι}

variable [Fintype ι] [Fintype 𝒰] [IsProbabilityMeasure μ]
  {X : ℝ} {W : ℕ → ℝ} {s₀ : State ι} {D₀ : Dress ι Ω Unit}

theorem Batch.Common.telescope (r : S.Common s₀) (ha : 0 ≤ A) (V₀ : S.Valid A 0 0 0 s₀ D₀)
    (hx : 0 ≤ X) (hw : ∀ t, 0 ≤ W t)
    (hW : ∀ t s, Reach S.base.frame 0 S.base.last s₀ t s → S.base.weight s ≤ W t)
    (last : ∀ s D, Reach S.base.frame 0 S.base.last s₀ S.base.last s →
      S.Valid A S.base.last 0 0 s D → |S.total s D| ≤ X) :
    |S.total s₀ D₀| ≤ branch s₀ *
      (X + ∑ t ∈ Ico 0 S.base.last, 2 * S.base.label * S.base.error S.weight A (t+1) (W t)) := by
  let E := fun t => S.base.error S.weight A (t+1) (W t)
  let R := fun t => X + ∑ k ∈ Ico t S.base.last, 2 * S.base.label * E k
  have he (t : ℕ) : 0 ≤ E t := Tower.error_nonneg (r.good S.origin) _ ha (hw t)
  have hr (t : ℕ) : 0 ≤ R t :=
    add_nonneg hx (sum_nonneg fun k _ => mul_nonneg (by positivity) (he k))
  suffices h : ∀ t ≤ S.base.last, ∀ s D, Reach S.base.frame 0 S.base.last s₀ t s →
      S.Valid A t 0 0 s D → |S.total s D| ≤ branch s * R t from
    h 0 (Nat.zero_le _) _ _ .start V₀
  intro t ht
  induction ht using Nat.decreasingInduction with
  | self =>
    intro s D hs V
    simp only [R, Ico_self, sum_empty, add_zero]
    exact (last _ _ hs V).trans
      (le_mul_of_one_le_left hx (by exact_mod_cast branch_pos s))
  | of_succ t ht ih =>
    have heq : R t = R (t+1) + 2 * S.base.label * E t := by
      unfold R
      rw [sum_eq_sum_Ico_succ_bot ht]
      ring
    rw [heq]
    exact r.advance ha ht (he t) (hr _) (fun s hs =>
      Tower.error_mono (r.good S.origin) S.weight ha (hW t s hs)) ih

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed
end
