module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Short intervals inside a single gap of the long-interval selection.

Maximizing the tilted sequence bounds the increment up to the next
record. The only other increments come from complete short intervals
and an inner remainder of length at most k₀ + J. This accounts directly
for the records lost in the greedy procedure of growth/budget.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget

/-- A list of short intervals inside (a,b], with room for a long
interval at a. The same clearance works for every interval further in. -/
structure Gap (x : ℕ → ℝ) (η : ℝ) (k₀ k J a b : ℕ) (L : List Segment) : Prop where
  admissible : Admissible x η k₀ k J b L
  short : ∀ s ∈ L, s.long = false
  clear : ∀ s ∈ L, a + J ≤ s.u

variable {x : ℕ → ℝ} {C η : ℝ} {k₀ k J a b : ℕ} {L M : List Segment}

theorem Gap.append (h : Gap x η k₀ k J a b L) (hab : a ≤ b)
    (hm : Admissible x η k₀ k J a M) : Admissible x η k₀ k J b (L ++ M) := by
  refine ⟨?_, ?_, List.pairwise_append.mpr ⟨h.admissible.ordered, hm.ordered, ?_⟩⟩
  · intro s hs
    rcases List.mem_append.mp hs with hl | hr
    · exact h.admissible.bounded s hl
    · exact (hm.bounded s hr).trans hab
  · intro s hs
    rcases List.mem_append.mp hs with hl | hr
    · exact h.admissible.valid s hl
    · exact hm.valid s hr
  · intro s hs t ht
    have h₁ := h.clear s hs
    have h₂ := hm.bounded t ht
    exact ⟨by omega, fun _ _ => by omega⟩

theorem Gap.longCount_eq_zero (h : Gap x η k₀ k J a b L) : longCount L = 0 := by
  have h' : ∀ s ∈ L, ¬s.long = true := fun s hs => by simp [h.short s hs]
  simp [longCount, List.filter_eq_nil_iff.mpr h']

theorem Gap.longGain_eq_zero (h : Gap x η k₀ k J a b L) : longGain x L = 0 := by
  have hs := h.short
  clear h
  induction L with
  | nil => simp [longGain]
  | cons s L ih =>
    have h₁ := hs s (.head _)
    have h₂ := ih (fun t ht => hs t (.tail s ht))
    simpa [longGain, h₁] using h₂

private theorem gap_cons {u v : ℕ} (hu : a + J ≤ u) (hl : u + k₀ = v)
    (hv : v ≤ b) (hr : IsRecord x (5/6) v) (h : Gap x η k₀ k J a u L) :
    Gap x η k₀ k J a b (⟨u, v, false⟩ :: L) := by
  have ht := h.admissible.mono (show u ≤ b by omega)
  refine ⟨⟨?_, ?_, List.pairwise_cons.mpr ⟨?_, ht.ordered⟩⟩, ?_, ?_⟩
  · intro s hmem
    rcases List.mem_cons.mp hmem with rfl | hs
    · exact hv
    · exact ht.bounded _ hs
  · intro s hmem
    rcases List.mem_cons.mp hmem with rfl | hs
    · exact ⟨hl, hr⟩
    · exact ht.valid _ hs
  · intro s hs
    exact ⟨h.admissible.bounded s hs, fun _ ht' => by simp [h.short s hs] at ht'⟩
  · intro s hmem
    rcases List.mem_cons.mp hmem with rfl | hs
    · rfl
    · exact h.short _ hs
  · intro s hmem
    rcases List.mem_cons.mp hmem with rfl | hs
    · exact hu
    · exact h.clear _ hs

/-- Increments on gaps are charged only once per selected short segment.
The term k₀ + J occurs once per gap regardless of its length. -/
theorem select_gap (hg : Growth x C) (hk₀ : 0 < k₀)
    (ha : IsRecord x (5/6) a) (hab : a ≤ b) (η : ℝ) (k J : ℕ) :
    ∃ L, Gap x η k₀ k J a b L ∧
      x b - x a ≤ 5/6 * ((b : ℝ) - a) +
        (2 + C) * (k₀ * (shortCount L : ℝ) + k₀ + J) := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    have hC := hg.nonneg
    obtain ⟨v, hav, hvb, hr, hd⟩ := ha.select hab
    by_cases h : a + J + k₀ ≤ v
    · let u := v - k₀
      have hu : a + J ≤ u := by unfold u; omega
      have he : u + k₀ = v := by unfold u; omega
      obtain ⟨L, hL, hcost⟩ := ih u (by omega) (by omega)
      refine ⟨_, gap_cons hu he hvb hr hL, ?_⟩
      have hvu : (v : ℝ) - u = k₀ := by
        rw [← he, Nat.cast_add, add_sub_cancel_left]
      have hi := hg.linear (show u ≤ v by omega)
      rw [hvu] at hi
      have hlen : shortCount (⟨u,v,false⟩ :: L) = shortCount L + 1 := by
        simp [shortCount]
      rw [hlen, Nat.cast_add, Nat.cast_one]
      linarith only [hd, hi, hcost, hvu, Nat.cast_nonneg (α := ℝ) k₀]
    · refine ⟨[], ⟨admissible_nil, by simp, by simp⟩, ?_⟩
      have hsmall : (v : ℝ) ≤ (a : ℝ) + J + k₀ := by
        exact_mod_cast (show v ≤ a + J + k₀ by omega)
      have hrem := mul_le_mul_of_nonneg_left
        (show (v : ℝ) - a ≤ (k₀ : ℝ) + J by linarith only [hsmall])
        (show 0 ≤ 2 + C by positivity)
      simp only [shortCount, List.filter_nil, List.length_nil, Nat.cast_zero, mul_zero,
        zero_add]
      linarith only [hd, hg.linear hav, hrem, (Nat.cast_le.mpr hav : (a : ℝ) ≤ v)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget
end
