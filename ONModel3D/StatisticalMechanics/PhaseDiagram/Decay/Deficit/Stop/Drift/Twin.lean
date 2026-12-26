module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Double

/-! Full prefix and divided costs for a squared low coefficient multiplying the current
tables. Any columns are allowed, including a single observable. See positive/insert.md (8),
(9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale Old Full Pick Level NewGain RowOn)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut (Paid)

/-- Number of terms after separating all marks and both low factors. -/
def twinCount (d n : ℕ) : ℕ := 2 * ((d+d).choose d * (n*n))

/-- The drift with two copies of the same low coefficient. -/
theorem paid_double {A : ℝ} (hA : 1 ≤ A) (d : ℕ) [NeZero d] [NeZero (d+d)] (hd : d+d ≤ 6) :
    ∃ D, 0 < D ∧
    ∀ {Ω V C ι : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      [Fintype ι] {T : Schatten.Tree Ω} {K J ℓ : ℕ} {Λ : Scale V} {N : ℕ → ℕ}
      {fixed : ∀ M, ℕ → Fin (N M)} {θ γ E : ℝ}, Λ.A = A → RankPlan Λ J ℓ →
      0 ≤ θ → θ ≤ 1 → (((d+d:ℕ):ℝ)+3)/2 ≤ θ*E → γ ≤ 1/2 →
      ∀ {site : Fin K → V} {m : ℕ} {I : Option (Set V)} {τ : Ω → ℕ}
        {U : Ω → Fin K → (Fin d → V) → ℝ} {G F : Ω → Fin K → Entry V → C → ℝ}
        {α α' η η' : Ω → ℝ} (P : Parts T fixed γ E site m Λ ℓ I U α α' ι), P.Twin →
        (∀ j : Fin K, ∀ ω, j.val < τ ω → Adds (square (U ω j)) (G ω j) (F ω j)) →
        (∀ ω j, Symmetric (G ω j)) → (∀ j : Fin K, T.Known j.val fun ω => G ω j) →
        (∀ ω, ∀ j : Fin K, Bands Λ ℓ (fun I => cellRows site m J Λ I j (G ω j)) (η ω) E) →
        (∀ ω, Cover (fun j : Fin K => cellRows site m J Λ none j (G ω j)) (η ω)) →
        (∀ ω, Cover (fun j : Fin K => cellRows site m J Λ I j (G ω j)) (η' ω)) →
        Paid T K fixed θ (D * price Λ) γ τ (twinCount d (Fintype.card ι))
          (fun j ω => cellRows site m J Λ I j (F ω j))
          (fun ω => ((d+d).choose d : ℝ) * (α ω * α ω * (2 * η' ω) + α ω * α' ω * (2 * η ω))) := by
  obtain ⟨D,hD,h⟩ := Cut.paid_product hA d d
  refine ⟨D,hD,fun {Ω V C ι} _ _ _ _ _ _ {T K J ℓ Λ N fixed θ γ E} hΛ hR hθ hθ1 hE hγ
    {site m I τ U G F α α' η η'} P hp hF hs hk hB hc hI => ?_⟩
  have h₁ (t : Bool) (S : Pick d d) (i k : ι) :
      Paid T K fixed θ (D * price Λ) γ τ 1 (P.double J G t S i k)
        (fun ω => P.cost (t && takes S) i ω * P.cost (t && !takes S) k ω *
          (2 * (if t then η ω else η' ω))) := by
    refine Paid.weaken ?_ (mul_le_mul_of_nonneg_left (hR.price_le hd) hD.le)
    refine h (Λ := fine K Λ) hΛ ((hR.fine K).toRanks hd) hθ hθ1 hE hγ
      (order S) (choose (d+d) t) Fin.val (W := fun ω => older site m J Λ (tag I (!t)) (G ω))
      (B₀ := fun ω => 2 * (if t then η ω else η' ω)) (P.ready (t && takes S) i)
      (P.ready (t && !takes S) k) (fun j _ => ?_) (fun ω => ?_) τ
    · exact (hk j).comp fun Y => rows site m (Fin.val : Fin (J+1) → ℕ) Λ (tag I (!t)) j Y
    · refine paired_window hR.height (rankBase_pos Λ) ?_
        (older_level site m J Λ (tag I (!t)) (hs ω))
        (hp.paired t (takes S) i ω (hs ω) (hB ω))
        (hp.paired t (!takes S) k ω (hs ω) (hB ω))
      cases t
      · exact cover_older site m J Λ I (hI ω)
      · exact cover_older site m J Λ none (hc ω)
  have h₂ := (Paid.sum fun t => Paid.sum fun S => Paid.sum fun i => Paid.sum (h₁ t S i)).left
    (top_out site m J (d+d))
  rw [Fintype.card_bool,Pick.card_pick,mul_one] at h₂
  refine h₂.congr (fun j ω hj => P.double_eq J (hF j ω hj)) fun ω => ?_
  have h₃ := P.double_total (fun ω => (hc ω).nonneg) (fun ω => (hI ω).nonneg) ω
  rwa [Pick.card_pick] at h₃

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
