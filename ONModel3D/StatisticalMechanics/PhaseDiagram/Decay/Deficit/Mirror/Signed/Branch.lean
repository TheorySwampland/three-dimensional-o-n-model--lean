module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed.Update
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Branch

/-! The branch count controls each signed successor jointly over all parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed

open Finset

open MeasureTheory Cumulant

variable {ι Ω 𝒰 : Type} [MeasurableSpace Ω] {μ : Measure Ω}

variable [DecidableEq ι] {S : Batch ι Ω 𝒰 μ} {A : ℝ} {j e e' : ℕ} {s : State ι}
  {D : Dress ι Ω Unit} {C : Finset (Option ι)} {f g i : ι}

open Fine.Choice (absorb)
variable [Fintype ι] [Fintype 𝒰] [IsProbabilityMeasure μ] {E X : ℝ}

theorem Batch.Valid.branch_le (V : S.Valid A j 2 2 s D) (h : S.Good) (ha : 0 ≤ A)
    (hj : j ≤ S.base.last) (hc : Close S.base.frame j s C f g) (hp : S.Pair j s C f g)
    (he : S.base.error S.weight A j (S.base.weight s) ≤ E) (hx : 0 ≤ X)
    (next : ∀ t d, Step S.base.frame j s t → order t < order s → S.Valid A j 2 2 t d →
      |S.total t d| ≤ branch t * X) :
    |S.total s D| ≤ branch s * (X + E) := by
  have hn : 0 ≤ E := (Tower.error_nonneg (h S.origin) S.weight ha
    (Tower.weight_pos (h S.origin) s).le).trans he
  by_cases hr : State.rest C f g = ∅
  · refine absorb (branch_pos s) hn ((V.near_last h ha hp hr).trans he) ?_
    refine (next _ _ (.last hc hr) (order_last hc) (V.last h hj hp hr)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast branch_last hc hr) hx
  refine absorb (branch_pos s) hn ((V.near_more h ha hp hr).trans he) ?_
  have hm := next _ _ (.merge hc hr) (order_merge V.family hc).le (V.merge h hj hp hr)
  have hs (T) (ht : T ∈ State.parts C f g) :=
    next _ _ (.split hc ht) (order_split V.family hc ht).le (V.split h hj hp ht)
  refine (abs_sub _ _).trans ((add_le_add hm ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hs))).trans ?_)
  rw [← sum_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast branch_sum V.family hc hr) hx

/-- All close pairs and all free-label tests used in the base history work for every parameter. -/
structure Batch.Common (S : Batch ι Ω 𝒰 μ) (s₀ : State ι) : Prop where
  good : S.Good
  close : ∀ t s, Reach S.base.frame 0 S.base.last s₀ t s → t < S.base.last →
    ∀ C f g, Close S.base.frame (t+1) s C f g → S.Pair (t+1) s C f g
  free : ∀ t s, Reach S.base.frame 0 S.base.last s₀ t s → t < S.base.last →
    ∀ i, State.Free S.base.frame (t+1) s i → S.Free (t+1) s i

variable {s₀ : State ι} {t : ℕ}

theorem Batch.Common.advance (r : S.Common s₀) (ha : 0 ≤ A)
    (ht : t < S.base.last) (he : 0 ≤ E) (hx : 0 ≤ X)
    (herr : ∀ s, Reach S.base.frame 0 S.base.last s₀ t s →
      S.base.error S.weight A (t+1) (S.base.weight s) ≤ E)
    (next : ∀ s D, Reach S.base.frame 0 S.base.last s₀ (t+1) s →
      S.Valid A (t+1) 0 0 s D → |S.total s D| ≤ branch s * X)
    (s : State ι) (D : Dress ι Ω Unit) (hs : Reach S.base.frame 0 S.base.last s₀ t s)
    (V : S.Valid A t 0 0 s D) :
    |S.total s D| ≤ branch s * (X + 2 * S.base.label * E) := by
  suffices h : ∀ m : ℕ, ∀ s D, Reach S.base.frame 0 S.base.last s₀ t s →
      S.Valid A (t+1) 2 2 s D → order s ≤ m →
      |S.total s D| ≤ branch s * (X + (m + S.base.label) * E) by
    have hm : order s ≤ S.base.label := (sum_le_sum fun C _ => Nat.sub_le _ _).trans V.card
    simpa only [two_mul] using h _ _ _ hs (V.next r.good) hm
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u D hu V hm
    by_cases hc : ∃ C f g, Close S.base.frame (t+1) u C f g
    · obtain ⟨C,f,g,c⟩ := hc
      have ho := order_last c
      have hm' : 0 < m := by omega
      let Y := X + ((m-1:ℕ) + (S.base.label:ℝ)) * E
      have hy : 0 ≤ Y := by unfold Y; positivity
      have eq : X + ((m:ℝ) + S.base.label) * E = Y + E := by
        unfold Y
        rw [Nat.cast_sub hm', Nat.cast_one]
        ring
      rw [eq]
      exact V.branch_le r.good ha ht c (r.close _ _ hu ht _ _ _ c) (herr _ hu) hy
        fun _ _ hstep ho' V' => ih (m-1) (by omega) _ _ (.step hu ht hstep) V' (by omega)
    push Not at hc
    obtain ⟨D',V',hD⟩ := V.update r.good ha (Nat.succ_pos t) ht (r.free _ _ hu ht)
    refine absorb (branch_pos u) (by positivity) (hD.trans ?_) (next _ _ (.next hu ht hc) V')
    exact mul_le_mul (by simp) (herr _ hu) (Tower.error_nonneg (r.good S.origin) _
      ha (Tower.weight_pos (r.good S.origin) u).le) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed
end
