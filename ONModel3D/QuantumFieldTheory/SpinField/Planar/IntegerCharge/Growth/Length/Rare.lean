module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Bad

/-! Exceptional index sets have vanishing relative size on the
specified prefixes. The same estimates apply to any subsequence
and to the union of the short and long exceptions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length

open History Filter NonGaussian.Long.Profile

variable {a b : ℕ → ℕ} {E F : Set ℕ} {ν : State} {η : ℝ} {P : ℕ → Prop}

theorem Rare.mono (h : Rare a E) (hs : F ⊆ E) : Rare a F := by
  intro ε hε
  exact (h ε hε).mono fun n hn => (Nat.cast_le.mpr (count_mono hs 0 (a n + 1))).trans hn

theorem Rare.union (h : Rare a E) (h' : Rare a F) : Rare a (E ∪ F) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with n hn hn'
  refine (Nat.cast_le.mpr (count_union E F 0 (a n + 1))).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add hn hn').trans_eq (by rw [← add_mul, add_halves])

theorem Rare.comp (h : Rare a E) (hb : StrictMono b) : Rare (a ∘ b) E :=
  fun ε hε => hb.tendsto_atTop.eventually (h ε hε)

theorem Rare.finite (ha : Tendsto a atTop atTop) (h : E.Finite) : Rare a E := by
  classical
  intro ε hε
  have ht : Tendsto (fun n => (a n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  filter_upwards [ht.eventually_ge_atTop (h.toFinset.card / ε)] with n hn
  refine le_trans ?_ ((div_le_iff₀' hε).mp hn)
  refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
  exact h.mem_toFinset.mpr (Finset.mem_filter.mp hi).2

theorem Prefix.comp (ha : Prefix ν a) (hb : StrictMono b) : Prefix ν (a ∘ b) where
  grows := ha.grows.comp hb.tendsto_atTop
  record n := ha.record (b n)
  upper := by
    obtain ⟨θ,hθ,ht⟩ := ha.upper
    exact ⟨θ,hθ,hb.tendsto_atTop.eventually ht⟩
  slow ρ τ hρ hr ht := (ha.slow ρ τ hρ hr ht).comp hb

theorem Prefix.exception (ha : Prefix ν a) (hs : Skips ν η a P) :
    Rare a {v | ¬ short ν v ∨ (Selected ν η v ∧ ¬ P v)} := by
  have h₀ : Rare a {v | ¬ short ν v} :=
    ha.slow (23/8) (1/8) (by norm_num) (by norm_num) (by norm_num)
  unfold Skips at hs
  rw [Set.ofPred_or]
  exact h₀.union hs

theorem Skips.slow (hs : Skips ν η a P) (ha : Prefix ν a)
    {ρ τ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 3) (ht : 0 < τ) :
    Skips ν η a (fun v => P v ∧ Slow (saved ν ρ) τ v) := by
  unfold Skips at hs ⊢
  refine (Rare.union hs (ha.slow ρ τ hρ hr ht)).mono ?_
  rintro v ⟨hv,hbad⟩
  by_cases hp : P v
  · exact Or.inr fun he => hbad ⟨hp,he⟩
  exact Or.inl ⟨hv,hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length
