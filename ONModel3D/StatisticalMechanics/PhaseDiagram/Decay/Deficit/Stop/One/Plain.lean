module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.PureSum

/-! An insertion into an unrestricted column. Since there is no mark on the old or new
slots, both locations can use the same decomposition of the new slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

open Ladder.Lift
variable {Ω V ι : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype ι]
  {K J ℓ d : ℕ} {T : Schatten.Tree Ω} {Λ : Scale V} {N : ℕ → ℕ}
  {fixed : ∀ M, ℕ → Fin (N M)} {θ γ E : ℝ}
  {site : Fin K → V} {m : ℕ} {τ : Ω → ℕ}
  {U : Ω → Fin K → (Fin d → V) → ℝ} {α α' : Ω → ℝ}

def plain (P : Parts T fixed γ E site m Λ ℓ none U α α' ι) :
    Parts T fixed γ E site m Λ ℓ none U α α ι where
  row _ := P.row false
  cost _ := P.cost false
  split t ω := by cases t <;> exact P.split false ω
  ready _ := P.ready false
  gain := P.gain
  total t ω := by cases t <;> exact P.total false ω

theorem paid_plain {A : ℝ} (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 6) :
    ∃ D, 0 < D ∧
    ∀ {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
      {K J ℓ : ℕ} {T : Schatten.Tree (Record K)} {Λ : Scale V} {N : ℕ → ℕ}
      {fixed : ∀ M, ℕ → Fin (N M)} {θ γ E : ℝ}, Λ.A = A → RankPlan Λ J ℓ →
      0 ≤ θ → θ ≤ 1 → ((d:ℝ)+3)/2 ≤ θ*E → γ ≤ 1/3 →
      ∀ {site : Fin K → V} {m : ℕ} {τ : Record K → ℕ}
        {U : Record K → Fin K → (Fin d → V) → ℝ} {G F : Stream K V}
        {α α' η : Record K → ℝ}, Parts T fixed γ E site m Λ ℓ none U α α' ι →
        (∀ k : Fin K, ∀ ξ, k.val < τ ξ → Adds (U ξ k) (G ξ k) (F ξ k)) →
        (∀ ξ k, Symmetric (G ξ k)) → (∀ k : Fin K, T.Known k.val fun ξ => G ξ k) →
        (∀ ξ, norm 4 (pulse site m J Λ none (G ξ)) ≤ η ξ) →
        Cut.Paid T K fixed θ (D * Lift.price Λ) γ τ (2 * Fintype.card ι)
          (fun k ξ => cellRows site m J Λ none k (F ξ k))
          (fun ξ => 2 * (α ξ * η ξ)) := by
  obtain ⟨D,hD,h⟩ := paid_step hA d hd
  refine ⟨D,hD,?_⟩
  intro V ι _ _ _ K J ℓ T Λ N fixed θ γ E hΛ hr hθ hθ' he hγ site m τ U G F α α' η P hF hs hk hI
  have h₁ (t : Bool) (i : ι) : Cut.Paid T K fixed θ (D * Lift.price Λ) γ τ 1
      ((plain P).single J G t i) (fun ξ => P.cost false i ξ * η ξ) := by
    refine h hΛ hr hθ hθ' he hγ t (P.ready false i) (adapted_stream site m J Λ (tag none (!t)) hk)
      (fun ξ => ?_) (fun ξ => stream_level site m J Λ (tag none (!t)) (hs ξ))
      (fun ξ => .inl (P.gain i ξ)) τ
    cases t <;> exact (norm_stream site m J Λ none (G ξ)).trans (hI ξ)
  have h₂ := (Cut.Paid.sum fun t => Cut.Paid.sum (h₁ t)).left (top_out site m J d)
  rw [Fintype.card_bool,mul_one] at h₂
  refine h₂.congr (fun k ξ hτ => (plain P).single_eq J (hF k ξ hτ)) (fun ξ => ?_)
  rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,← sum_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (P.total false ξ) ((norm_nonneg _ _).trans (hI ξ))) zero_le_two

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
