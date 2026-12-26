module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low

/-! Drift with one low factor and one observed factor. In the marked case the gain comes
from the observation rows on the old slots. See positive/insert.md (4), (8), (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale Old Full Level NewGain FlowOn)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut (Paid)

variable {V C Ω ι : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype Ω] [Fintype ι] {T : Schatten.Tree Ω} {K J ℓ d : ℕ} {Λ : Scale V}
  {N : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (N M)} {θ γ E : ℝ} {site : Fin K → V} {m : ℕ}
  {I : Option (Set V)} {U : Ω → Fin K → (Fin d → V) → ℝ} {α α' η η' : Ω → ℝ}

/-- The product at a step after choosing a part and a position of the mark. -/
def Parts.single [NeZero d] (P : Parts T fixed γ E site m Λ ℓ I U α α' ι)
    (J : ℕ) (G : Ω → Fin K → Entry V → C → ℝ) (t : Bool) (i : ι) (j : Fin K) (ω : Ω) :
    Matrix (Full (Slot V K) d (J+1)) C ℝ :=
  singleStep Λ d t (P.row t i ω) (stream site m J Λ (tag I (!t)) (G ω)) j

omit [Fintype C] [DecidableEq C] in
theorem Parts.single_eq [NeZero d] (P : Parts T fixed γ E site m Λ ℓ I U α α' ι)
    (J : ℕ) {G F : Ω → Fin K → Entry V → C → ℝ} {j : Fin K} {ω : Ω}
    (h : Adds (U ω j) (G ω j) (F ω j)) :
    cellRows site m J Λ I j (F ω j) =
      (out site m J d)ᵀ * ∑ t, ∑ i, P.single J G t i j ω := by
  rw [cell_select site m J Λ I j h]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [← rows_old]
  change select Λ d t (sheet site m (tag I t) (U ω) j)
    (older site m J Λ (tag I (!t)) (G ω) j) = _
  rw [P.split]
  unfold single
  rw [← singleStep_sum,singleStep_eq]
  rfl

theorem Parts.single_total (P : Parts T fixed γ E site m Λ ℓ I U α α' ι)
    (hη : ∀ ω, 0 ≤ η ω) (hη' : ∀ ω, 0 ≤ η' ω) (ω : Ω) :
    (∑ t, ∑ i, P.cost t i ω * (if t then η ω else η' ω)) ≤ α ω * η' ω + α' ω * η ω := by
  rw [Fintype.sum_bool,add_comm,← sum_mul,← sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (P.total false ω) (hη' ω))
    (mul_le_mul_of_nonneg_right (P.total true ω) (hη ω))

/-- One homogeneous insertion into an observed noise coefficient, in the full endpoint
space. Neither the bounds nor the number of terms depend on the final order. -/
theorem paid_single {A : ℝ} (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 6) : ∃ D, 0 < D ∧
    ∀ {Ω V C ι : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      [Fintype ι] {T : Schatten.Tree Ω} {K J ℓ : ℕ} {Λ : Scale V} {N : ℕ → ℕ}
      {fixed : ∀ M, ℕ → Fin (N M)} {θ γ E : ℝ}, Λ.A = A → RankPlan Λ J ℓ →
      0 ≤ θ → θ ≤ 1 → ((d:ℝ)+3)/2 ≤ θ*E → γ ≤ 1/3 →
      ∀ {site : Fin K → V} {m : ℕ} {I : Option (Set V)} {τ : Ω → ℕ}
        {U : Ω → Fin K → (Fin d → V) → ℝ} {G F : Ω → Fin K → Entry V → C → ℝ}
        {α α' η η' : Ω → ℝ}, Parts T fixed γ E site m Λ ℓ I U α α' ι →
        (∀ j : Fin K, ∀ ω, j.val < τ ω → Adds (U ω j) (G ω j) (F ω j)) →
        (∀ ω j, Symmetric (G ω j)) → (∀ j : Fin K, T.Known j.val fun ω => G ω j) →
        (∀ ω, Bands Λ ℓ (fun I => pulse site m J Λ I (G ω)) (η ω) (2*E)) →
        (∀ ω, norm 4 (pulse site m J Λ I (G ω)) ≤ η' ω) →
        Paid T K fixed θ (D * price Λ) γ τ (2 * Fintype.card ι)
          (fun j ω => cellRows site m J Λ I j (F ω j))
          (fun ω => α ω * η' ω + α' ω * η ω) := by
  obtain ⟨D,hD,h⟩ := paid_step hA d hd
  refine ⟨D,hD,fun {Ω V C ι} _ _ _ _ _ _ {T K J ℓ Λ N fixed θ γ E} hΛ hR hθ hθ1 hE hγ
    {site m I τ U G F α α' η η'} P hF hs hk hB hI => ?_⟩
  have h₁ (t : Bool) (i : ι) : Paid T K fixed θ (D * price Λ) γ τ 1 (P.single J G t i)
      (fun ω => P.cost t i ω * (if t then η ω else η' ω)) := by
    refine h hΛ hR hθ hθ1 hE hγ t (P.ready t i) (adapted_stream site m J Λ (tag I (!t)) hk)
      (fun ω => ?_) (fun ω => stream_level site m J Λ (tag I (!t)) (hs ω)) (fun ω => ?_) τ
    · refine (norm_stream site m J Λ (tag I (!t)) (G ω)).trans ?_
      cases t
      · exact hI ω
      · exact (hB ω).1
    · cases t
      · exact .inl (P.gain i ω)
      · exact .inr (flowOn_of_bands site m J Λ (hs ω) (hB ω))
  have h₂ := (Paid.sum fun t => Paid.sum (h₁ t)).left (top_out site m J d)
  rw [Fintype.card_bool,mul_one] at h₂
  exact h₂.congr (fun j ω hj => P.single_eq J (hF j ω hj))
    (P.single_total (fun ω => (norm_nonneg _ _).trans (hB ω).1)
      (fun ω => (norm_nonneg _ _).trans (hI ω)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
