module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Record
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Point
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Point

/-! Reserve sixty layers next to the mirror when choosing the release of a signed label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past

open Finset MeasureTheory Cumulant Cumulant.Model
open Mirror.Merge (Levels)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {x z : ι → Site} {τ d : ι → ℕ}
  {g : ι → ℝ} {P : Param} {p : ℤ}
  {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {β C : ℝ}
  {ε c L b ρ Z₀ : ℝ} {a n J m q : ℕ} {Z : SpinConfiguration N → ℝ}

variable {T : Finset ι}

theorem plan (hl : Levels ((n:ℝ)^20) L J) (hL : 1 ≤ L)
    (ht : Retain (((n^5:ℕ):ℝ)^20) L x z d T) :
    ∃ τ : ι → ℕ, pending τ 0 = T ∧ Plan x z τ d (saving T L d) (n^20) L (1/10^6) J := by
  have he : ((n^5:ℕ):ℝ)^20 = ((n:ℝ)^20)^5 := by
    push_cast; rw [← pow_mul,← pow_mul]
  rw [he] at ht
  refine plan_from (by push_cast; exact hl.base) hL (m := 61) (r := 200)
    (by decide) (by decide) (by decide) (by push_cast; exact hl.high) (by norm_num) ?_ ht.step ?_
  · intro k hk
    have h := ht.side k hk
    rw [← pow_mul] at h
    push_cast
    exact h
  · intro k hk
    refine (ht.sep k hk).mono ?_
    unfold margin
    push_cast
    have : 0 < L := zero_lt_one.trans_le hL
    have : (n:ℝ)^20 ≤ ((n:ℝ)^20)^5 := le_self_pow₀ hl.base.le (by decide)
    gcongr

theorem cost_full (hl : Levels ((n:ℝ)^20) L J) (hL : 1 ≤ L) (hn : 15 ≤ (n:ℝ))
    (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (hr : 1 ≤ Fintype.card ι) (hd : Fintype.card ι ≤ n)
    {t : ℕ} {s : State ι} (hs : Reach (frame (choice (1/10^6) c a n m J L b ρ) x ∅) 0 J
      (initial {block ι}) t s) :
    Cumulant.cost ((n^20:ℕ):ℝ) L ρ (1/10^6) J t s ≤ weight ((n:ℝ)^20) L x := by
  have hg : (n:ℝ) ≤ ((n:ℝ)^20) := le_self_pow₀ (by linarith) (by decide)
  have hj : Levels ((n^20:ℕ):ℝ) L J := by simpa only [Nat.cast_pow] using hl
  have hm : Wide ((n^20:ℕ):ℝ) L {block ι} x := by
    intro _ C hC
    rw [mem_singleton.mp hC]
    exact Or.inl (mem_insert_self _ _)
  refine le_trans (cost_weight (by simp only [choice,Nat.cast_pow]; exact hn.trans hg)
    (by simp only [choice,Nat.cast_pow]; exact (Nat.cast_le.mpr hd).trans hg) hρ₀ hρ
    (by norm_num [choice]) le_rfl hL (fun l hv => hj.upper hv (by decide) (by norm_num [choice]))
    hj.low (full_family hr) (fun k => ⟨_,mem_singleton_self _,full_contains k⟩) hm hs) ?_
  simp only [choice,Nat.cast_pow,le_refl]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past
end
