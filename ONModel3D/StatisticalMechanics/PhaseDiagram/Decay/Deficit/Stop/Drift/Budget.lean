module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Ready

/-! The two clocks for products. The factor coming from the old table can be path-dependent
in both estimates. The fixed cut uses no adaptedness. The variation cut uses only the
predictable density of the product. See positive/insert.md (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Matrix Finset Schatten
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

variable {Ω R C : Type} [Fintype Ω] [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
  {T : Schatten.Tree Ω} {K : ℕ} {G : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (G M)}
  {θ c₀ γ : ℝ} {τ : Ω → ℕ} {F : ℕ → Ω → Matrix R C ℝ} {a : Ω → ℝ}

/-- Paying for a drift using a predictable nonnegative density. -/
theorem paid_density {x : ℕ → Ω → ℝ} (hγ : γ ≤ 1/2) (h0 : ∀ j ω, 0 ≤ x j ω)
    (hx : ∀ j < K, T.Known j (x j)) (ha : ∀ ω, ∑ j ∈ range K, x j ω ≤ a ω)
    (hs : ∀ ω J, (∀ j ∈ J, j < K) → Row.Splits K (fun j => F j ω) (· ∈ J)
      (c₀ * ((∑ j ∈ J, x j ω) ^ (1-θ) * a ω ^ θ))) :
    Paid T K fixed θ c₀ γ τ 1 (fun j ω => F j ω) a := by
  let S : Term T K R C fixed θ c₀ γ := {
    drift := F
    clock := variationClock x
    size := fun ω J => ∑ j ∈ J, x j ω
    full := a
    known := variationClock_known hx
    clock_nonneg := variationClock_nonneg h0
    size_nonneg := fun ω J => sum_nonneg fun j _ => h0 j ω
    full_nonneg := fun ω => (sum_nonneg fun j _ => h0 j ω).trans (ha ω)
    splits := hs
    small := fun {M} hM {d} hd ω hω {_} f hf =>
      variation_sum hM hd hγ h0 ((ha ω).trans hω) f fun i e he => (hf i e he).1 }
  exact Term.Whole.paid (S := S) ha (fun _ _ _ => rfl) fun _ => le_rfl

/-- Paying for a product with one fixed-cut low factor. -/
theorem paid_static {O D D' : Type} [Fintype O] [Fintype D] [DecidableEq D]
    [Fintype D'] [DecidableEq D'] {time : O → ℕ} {X : Ω → Matrix O D ℝ}
    {Y : Ω → Matrix O D' ℝ} {α β B : Ω → ℝ} (hX : Ready T K fixed γ time X α)
    (hY : Ready T K fixed γ time Y β) (hS : Static K fixed γ time X α)
    (hB : ∀ ω, 0 ≤ B ω)
    (hs : ∀ ω J, (∀ j ∈ J, j < K) → Row.Splits K (fun j => F j ω) (· ∈ J)
      (c₀ * ((norm 4 (within time J (X ω)) * norm 4 (within time J (Y ω)) * B ω) ^ (1-θ) *
        (α ω * β ω * B ω) ^ θ))) :
    Paid T K fixed θ c₀ γ τ 1 (fun j ω => F j ω) (fun ω => α ω * β ω * B ω) := by
  have h₁ (ω : Ω) : α ω * norm 4 (B ω • Y ω) ≤ α ω * β ω * B ω := by
    rw [Schatten.norm_smul (by norm_num),abs_of_nonneg (hB ω),mul_comm (B ω),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hY.bounded ω) (hX.nonneg ω)) (hB ω)
  let S : Term T K R C fixed θ c₀ γ := fixedTerm (time' := time) (Y := fun ω => B ω • Y ω)
    hX.nonneg hS F (fun ω => α ω * β ω * B ω) h₁ fun ω J hJ => by
      rw [norm_smul_within time J (hB ω),mul_comm (B ω),← mul_assoc _ _ (B ω)]
      exact hs ω J hJ
  refine Term.Whole.paid (S := S) (fun ω => ?_) (fun _ _ _ => rfl) (fun _ => le_rfl)
  exact (mul_le_mul ((norm_within_le _ _ _).trans (hX.bounded ω)) (norm_within_le _ _ _)
    (norm_nonneg _ _) (hX.nonneg ω)).trans (h₁ ω)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end
