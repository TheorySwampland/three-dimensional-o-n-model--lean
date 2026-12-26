module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Single

/-! One homogeneous insertion charged for all separated column increments, by the same
factorization as for the drift of the pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

namespace Charge

theorem single {A : ℝ} (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 6) :
    ∃ D, 0 < D ∧
    ∀ {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
      {K J ℓ : ℕ} {T : Schatten.Tree (Record K)} {Λ : Scale V} {N : ℕ → ℕ}
      {fixed : ∀ M, ℕ → Fin (N M)} {θ γ E : ℝ}, Λ.A = A → Lift.RankPlan Λ J ℓ →
      0 ≤ θ → θ ≤ 1 → ((d:ℝ)+3)/2 ≤ θ*E → γ ≤ 1/3 →
      ∀ {site : Fin K → V} {m : ℕ} {I : Option (Set V)} {τ : Record K → ℕ}
        {U : Record K → Fin K → (Fin d → V) → ℝ} {G F : Stream K V}
        {α α' η η' : Record K → ℝ}, (∀ ξ, τ ξ ≤ K) →
        Lift.Parts T fixed γ E site m Λ ℓ I U α α' ι →
        (∀ k : Fin K, ∀ ξ, k.val < τ ξ → Lift.Adds (U ξ k) (G ξ k) (F ξ k)) →
        (∀ ξ k, Lift.Symmetric (G ξ k)) → (∀ k : Fin K, T.Known k.val fun ξ => G ξ k) →
        (∀ ξ, Lift.Bands Λ ℓ (fun I => Lift.pulse site m J Λ I (G ξ)) (η ξ) (2*E)) →
        (∀ ξ, norm 4 (Lift.pulse site m J Λ I (G ξ)) ≤ η' ξ) →
        Charge site m J Λ I τ F
          (fun ξ => D * Lift.price Λ * (α ξ * η' ξ + α' ξ * η ξ)) := by
  obtain ⟨D₀,hD₀⟩ := ratio
  obtain ⟨D,hD,h⟩ := Lift.paid_single hA d hd
  refine ⟨D₀ * D,mul_pos hD₀.pos hD,?_⟩
  intro V ι _ _ _ K J ℓ T Λ N fixed θ γ E hΛ hr hθ hθ' he hγ site m I τ U G F α α' η η'
    hτ P hF hs hk hB hU
  have ht (z : Mask K) := h hΛ hr hθ hθ' he hγ (τ := τ) (G := (z.shift d).act G)
    (F := z.act F) P (fun k ξ hτ => z.adds (hF k ξ hτ))
    (fun ξ k => (z.shift d).symmetric (hs ξ k)) (fun k => (z.shift d).known_tree (hk k))
    (fun ξ => (z.shift d).pulse_bands (hB ξ))
    (fun ξ => ((z.shift d).pulse_le _ _ _ _ _ _).trans (hU ξ))
  simpa only [mul_assoc] using of_paid hD₀ ht hθ hθ' (mul_pos hD (Lift.price_pos Λ)).le hτ

end Charge

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
