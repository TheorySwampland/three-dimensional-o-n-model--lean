module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Upper
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Rectangle

/-! Passing from full prefix costs to the inputs of the diagonal and rectangular estimates at
the common stop. See positive/insert.md (4) and positive/controller.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

theorem sum_raise_held {Ω n X : Type} {K : ℕ} {act : ℕ → Ω → Prop} {τ : Ω → ℕ}
    (hτ : ∀ k < K, ∀ ω, k < τ ω ↔ live act k ω) (e : n → ℕ) (c c' : n → ℝ) (p : n → X)
    (F : ℕ → Ω → X → X → ℝ) (ω : Ω) {s : ℕ} (hs : s ≤ K) :
    ∑ j ∈ range s, raise e c c' p j (held (live act) F j ω) =
      ∑ j ∈ range (min s (τ ω)), raise e c c' p j (F j ω) := by
  classical
  have h₁ : range (min s (τ ω)) = (range s).filter (· < τ ω) := by
    ext j; simp only [mem_range,lt_min_iff,mem_filter]
  rw [h₁,sum_filter]
  refine sum_congr rfl fun j hj => ?_
  simp only [hτ j ((mem_range.mp hj).trans_le hs)]
  split_ifs with h
  · rw [held_on h]
  · rw [held_off h]
    ext a b
    simp [raise]

/-- Input of `frame_bound` from the full prefix costs. -/
theorem rough_held : ∃ C > 0, ∀ {Ω n X : Type} [Fintype n] [DecidableEq n] {K : ℕ}
    {act : ℕ → Ω → Prop} {τ : Ω → ℕ}, (∀ k < K, ∀ ω, k < τ ω ↔ live act k ω) →
    ∀ {e : n → ℕ} {c c' : n → ℝ} {p : n → X} {F : ℕ → Ω → X → X → ℝ} {a : Ω → ℝ},
      (∀ ω, Row.Splits K (fun j => raise e c c' p j (F j ω)) (· < τ ω) (a ω)) →
      (∀ ω, 0 ≤ C * a ω) ∧ ∀ ω, Rough K (fun s => ∑ j ∈ range s,
        raise e c c' p j (held (live act) F j ω)) (C * a ω) := by
  obtain ⟨C,hC,h⟩ := Row.rough_of_splits
  exact ⟨C,hC,fun {_ _ _} _ _ {_ _ _} hτ {_ _ _ _ _ _} hs =>
    ⟨fun ω => mul_nonneg hC.le (hs ω).nonneg,fun ω => (h (hs ω)).congr
      fun _ h₁ => (sum_raise_held hτ _ _ _ _ _ ω h₁).symm⟩⟩

/-- Input of `halted_bound` from the full prefix costs on a diagonal block. -/
theorem upper_held : ∃ C, 0 ≤ C ∧ ∀ {Ω n X : Type} [Fintype n] [DecidableEq n] {K : ℕ}
    {act : ℕ → Ω → Prop} {τ : Ω → ℕ}, (∀ k < K, ∀ ω, k < τ ω ↔ live act k ω) →
    ∀ {e : n → ℕ} {c : n → ℝ} {p : n → X} {F : ℕ → Ω → X → X → ℝ} {a : Ω → ℝ},
      (∀ ω, Row.Splits K (fun j => raise e c c p j (F j ω)) (· < τ ω) (a ω)) →
      (∀ ω, ∀ j < τ ω, ∀ x y, F j ω x y = F j ω y x) →
      ∃ B : Ω → Matrix n n ℝ, (∀ ω, (B ω).PosSemidef) ∧ (∀ ω, norm 4 (B ω) ≤ C * a ω) ∧
        ∀ ω, ∀ s ≤ K, Below (∑ j ∈ range s, lift e c p j (held (live act) F j ω)) (B ω) := by
  obtain ⟨C,hC,h⟩ := Row.upper_of_splits
  refine ⟨C,hC,fun {Ω n X} _ _ {K act τ} hτ {e c p F a} hs hF => ?_⟩
  choose B hB h₁ h₂ using fun ω => h (hs ω) fun j hj => raise_transpose j (hF ω j hj)
  refine ⟨B,hB,h₁,fun ω s h₃ => ?_⟩
  change Below (∑ j ∈ range s, raise e c c p j (held (live act) F j ω)) (B ω)
  rw [sum_raise_held hτ _ _ _ _ _ _ h₃]
  exact h₂ ω s

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
