module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Single
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Twin

/-! Two insertions of the same homogeneous factor. The common price includes restrictions
to the segments separately at each output order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

namespace Charge

theorem twin {A : ℝ} (hA : 1 ≤ A) (d : ℕ) [NeZero d] [NeZero (d+d)] (hd : d+d ≤ 6) :
    ∃ D, 0 < D ∧
    ∀ {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
      {K J ℓ : ℕ} {T : Schatten.Tree (Record K)} {Λ : Scale V} {N : ℕ → ℕ}
      {fixed : ∀ M, ℕ → Fin (N M)} {θ γ E : ℝ}, Λ.A = A → Lift.RankPlan Λ J ℓ →
      0 ≤ θ → θ ≤ 1 → (((d+d:ℕ):ℝ)+3)/2 ≤ θ*E → γ ≤ 1/2 →
      ∀ {site : Fin K → V} {m : ℕ} {I : Option (Set V)} {τ : Record K → ℕ}
        {U : Record K → Fin K → (Fin d → V) → ℝ} {G F : Stream K V}
        {α α' η η' : Record K → ℝ}, (∀ ξ, τ ξ ≤ K) →
        ∀ P : Lift.Parts T fixed γ E site m Λ ℓ I U α α' ι, P.Twin →
        (∀ k : Fin K, ∀ ξ, k.val < τ ξ → Lift.Adds (Lift.square (U ξ k)) (G ξ k) (F ξ k)) →
        (∀ ξ k, Lift.Symmetric (G ξ k)) → (∀ k : Fin K, T.Known k.val fun ξ => G ξ k) →
        (∀ ξ, ∀ k : Fin K, Lift.Bands Λ ℓ
          (fun I => Lift.cellRows site m J Λ I k (G ξ k)) (η ξ) E) →
        (∀ ξ, ∀ z : Mask K, Lift.Cover
          (fun k : Fin K => Lift.cellRows site m J Λ none k (z.act G ξ k)) (η ξ)) →
        (∀ ξ, ∀ z : Mask K, Lift.Cover
          (fun k : Fin K => Lift.cellRows site m J Λ I k (z.act G ξ k)) (η' ξ)) →
        Charge site m J Λ I τ F
          (fun ξ => D * Lift.price Λ * (((d+d).choose d : ℝ) *
            (α ξ * α ξ * (2 * η' ξ) + α ξ * α' ξ * (2 * η ξ)))) := by
  obtain ⟨D₀,hD₀⟩ := ratio
  obtain ⟨D,hD,h⟩ := Lift.paid_double hA d hd
  refine ⟨D₀ * D,mul_pos hD₀.pos hD,?_⟩
  intro V ι _ _ _ K J ℓ T Λ N fixed θ γ E hΛ hr hθ hθ' he hγ site m I τ U G F α α' η η'
    hτ P hP hF hs hk hB hC hU
  have ht (z : Mask K) := h hΛ hr hθ hθ' he hγ (τ := τ) (G := (z.shift (d+d)).act G)
    (F := z.act F) P hP (fun k ξ hτ => z.adds (hF k ξ hτ))
    (fun ξ k => (z.shift (d+d)).symmetric (hs ξ k)) (fun k => (z.shift (d+d)).known_tree (hk k))
    (fun ξ k => (z.shift (d+d)).cell_bands (hB ξ k))
    (fun ξ => hC ξ _) (fun ξ => hU ξ _)
  simpa only [mul_assoc] using of_paid hD₀ ht hθ hθ' (mul_pos hD (Lift.price_pos Λ)).le hτ

end Charge

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
