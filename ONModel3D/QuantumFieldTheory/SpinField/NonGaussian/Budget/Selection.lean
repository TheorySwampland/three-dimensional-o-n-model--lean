module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Selection in growth/budget.md (4)–(5). The outer exponent N can
precede the first usable long interval by an arbitrarily long gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget

/-- The gain Z outside the long intervals admits two bounds. The first
uses long records, the second accounts for every selected short interval.
There is one terminal remainder of length at most k. -/
structure Selection (x : ℕ → ℝ) (C η : ℝ) (k₀ k J N : ℕ) (L : List Segment) : Prop
    extends Admissible x η k₀ k J N L where
  slow : gapGain x N L ≤ (1 + η) * gapLength k N L + (2 + C) * k
  short : gapGain x N L ≤ 5/6 * gapLength k N L +
    (2 + C) * (k₀ * (shortCount L : ℝ) +
      ((k₀ : ℝ) + J) * ((longCount L : ℝ) + 1) + k)

variable {x : ℕ → ℝ} {C η : ℝ} {k₀ k J N u v : ℕ} {L M : List Segment}

private theorem long_cons (h : Admissible x η k₀ k J u L)
    (he : u + k = v) (hr : IsRecord x (1 + η) v) :
    Admissible x η k₀ k J v (⟨u,v,true⟩ :: L) := by
  refine ⟨?_, ?_, List.pairwise_cons.mpr ⟨?_, h.ordered⟩⟩
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | ht
    · exact le_rfl
    · exact (h.bounded _ ht).trans (by omega)
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | ht
    · exact ⟨he, hr⟩
    · exact h.valid _ ht
  · intro s hs
    exact ⟨h.bounded s hs, by simp⟩

private theorem length_step (h : Gap x η k₀ k J v N M) (he : u + k = v) :
    gapLength k N (M ++ ⟨u,v,true⟩ :: L) = (N : ℝ) - v + gapLength k u L := by
  rw [gapLength, longCount_append, h.longCount_eq_zero, zero_add, longCount_cons]
  simp only [↓reduceIte, Nat.cast_add, Nat.cast_one, gapLength]
  have hj : (u : ℝ) + k = v := by exact_mod_cast he
  linarith only [hj]

private theorem gain_step (h : Gap x η k₀ k J v N M) :
    gapGain x N (M ++ ⟨u,v,true⟩ :: L) = x N - x v + gapGain x u L := by
  rw [gapGain, longGain_append, h.longGain_eq_zero, zero_add, longGain_cons]
  simp only [↓reduceIte, gapGain]
  linarith only

/-- Greedy two-length selection. All selected outer exponents are
historical records, even if N itself is not a record of either kind. -/
theorem select (hg : Growth x C) (hη : 0 ≤ η) (hk₀ : 0 < k₀) (hk : 0 < k)
    (J N : ℕ) : ∃ L, Selection x C η k₀ k J N L := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    obtain ⟨v, _, hv, hr, hd⟩ := (record_zero x (1 + η)).select (Nat.zero_le N)
    have hr₀ := hr.of_le (show 5/6 ≤ 1 + η by linarith only [hη])
    obtain ⟨M, hM, hm⟩ := select_gap hg hk₀ hr₀ hv η k J
    by_cases h : k ≤ v
    · let u := v - k
      have he : u + k = v := Nat.sub_add_cancel h
      obtain ⟨L, hL⟩ := ih u (by omega)
      refine ⟨_, ⟨hM.append hv (long_cons hL.toAdmissible he hr), ?_, ?_⟩⟩
      · rw [gain_step hM, length_step hM he]
        linarith only [hL.slow, hd]
      · rw [gain_step hM, length_step hM he, shortCount_append, longCount_append,
          hM.longCount_eq_zero, zero_add, longCount_cons, shortCount_cons]
        simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
        linarith only [hL.short, hm]
    · have hC := hg.nonneg
      have hkv : (v : ℝ) ≤ k := by exact_mod_cast le_of_not_ge h
      have htail := hg.linear (Nat.zero_le v)
      rw [Nat.cast_zero, sub_zero] at htail
      have hrem := htail.trans (mul_le_mul_of_nonneg_left hkv (by positivity))
      refine ⟨M, ⟨hM.admissible, ?_, ?_⟩⟩
      · rw [gapGain, gapLength, hM.longGain_eq_zero, hM.longCount_eq_zero,
          Nat.cast_zero, mul_zero, sub_zero, sub_zero]
        have hp : 0 ≤ (1 + η) * v := by positivity
        linarith only [hd, hrem, hp]
      · rw [gapGain, gapLength, hM.longGain_eq_zero, hM.longCount_eq_zero,
          Nat.cast_zero, mul_zero, sub_zero, sub_zero]
        linarith only [hm, hrem, Nat.cast_nonneg (α := ℝ) v]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget
end
