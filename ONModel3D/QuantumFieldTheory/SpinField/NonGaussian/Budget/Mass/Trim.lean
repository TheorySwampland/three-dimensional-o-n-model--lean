module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Mass.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The number of discarded final intervals and the minimum starting
scale in growth/long.md are independent. In particular, a final selected
interval can have a very large starting scale when there are long gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget

variable {x M : ℕ → ℝ} {η C c τ : ℝ} {I V T k₀ k J N : ℕ} {L S : List Segment}

/-- A deterministic bound for deleting intervals at arbitrary positions. -/
theorem Admissible.cost_sublist (h : Admissible x η k₀ k J N L)
    (hg : Growth x C) (hc : 0 ≤ c) (hτ : 0 ≤ τ) (hs : S.Sublist L) :
    totalCost x c τ L ≤ totalCost x c τ S +
      ((L.length : ℝ) - S.length) * ((k : ℝ) + C / 2 + c) := by
  induction hs generalizing N with
  | slnil => simp
  | cons s _ ih =>
    have hu := (h.valid s List.mem_cons_self).cost_le hg hc hτ
    rw [totalCost_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [hu, ih h.tail]
  | cons_cons s _ ih =>
    rw [totalCost_cons, totalCost_cons, List.length_cons, List.length_cons, Nat.cast_add,
      Nat.cast_add]
    linarith only [ih h.tail]

/-- Charges need only hold after I intervals, above the scale threshold V
and outside the final T intervals. Every step still has a retention ≤ 1. -/
structure TrimmedMassBounds (x : ℕ → ℝ) (c τ : ℝ) (I V T : ℕ)
    (L : List Segment) (M : ℕ → ℝ) : Prop where
  positive : ∀ i ≤ L.length, 0 < M i
  decreasing : ∀ i < L.length, M (i + 1) ≤ M i
  charge : ∀ (i : ℕ) (hi : i < L.length), I ≤ i → V ≤ L[i].v → i + T < L.length →
    L[i].cost x c τ ≤ -Real.logb 2 (M (i + 1) / M i)

theorem MassBounds.trim (h : MassBounds x c τ I V L M) (T : ℕ) :
    TrimmedMassBounds x c τ I V T L M :=
  ⟨h.positive, h.decreasing, fun i hi hI hV _ => h.charge i hi hI hV⟩

theorem TrimmedMassBounds.prefix (h : TrimmedMassBounds x c τ I V T L M) :
    MassBounds x c τ I V (L.take (L.length - T)) M := by
  have hb := List.length_take_le' (L.length - T) L
  refine ⟨fun i hi => h.positive i (hi.trans hb), fun i hi => h.decreasing i (hi.trans_le hb), ?_⟩
  intro i hi hI hV
  rw [List.getElem_take] at hV ⊢
  have hl := hi.trans_le (List.length_take_le _ _)
  exact h.charge i (hi.trans_le hb) hI hV (by omega)

/-- The ratio used in the total bound still refers to the full sequence.
The loss per omitted interval does not depend on the outer exponent. -/
theorem TrimmedMassBounds.total (h : TrimmedMassBounds x c τ I V T L M)
    (hg : Growth x C) (hL : Admissible x η k₀ k J N L)
    (hk₀ : 0 < k₀) (hk : 0 < k) (hc : 0 ≤ c) (hτ : 0 ≤ τ) :
    totalCost x c τ L ≤ -Real.logb 2 (M L.length / M 0) +
      ((I : ℝ) + V + T) * ((k : ℝ) + C / 2 + c) := by
  let S := L.take (L.length - T)
  have hs : S.Sublist L := List.take_sublist _ _
  have hb := h.prefix.total hg (hL.sublist hs) hk₀ hk hc hτ
  have hl : (L.length : ℝ) - S.length ≤ T := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show L.length ≤ T + S.length by unfold S; rw [List.length_take]; omega)
  have hC := hg.nonneg
  have he := mul_le_mul_of_nonneg_right hl (show 0 ≤ (k : ℝ) + C / 2 + c by positivity)
  have hend : ∀ i ≤ L.length, M L.length ≤ M i := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact ih.trans (h.decreasing i hi)
  have hm := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (div_pos (h.positive _ le_rfl) (h.positive _ (Nat.zero_le _)))
    (div_le_div_of_nonneg_right (hend _ hs.length_le) (h.positive _ (Nat.zero_le _)).le)
  have hd := hL.cost_sublist hg hc hτ hs
  unfold S at *
  linarith only [hb, he, hm, hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget
end
