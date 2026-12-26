module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Cost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Sum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pinch.Known
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Product
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Operation

/-! Low tensor decompositions used by the two kinds of drift. The tag indicates whether
the first-slot restriction has been assigned to this low factor. See positive/insert.md (8)
and positive/pinch.md (6)–(8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale Old Full Level NewGain FlowOn)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
  (Ready Paid Adapted)

variable {V C Ω ι : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype Ω] [Fintype ι] {T : Schatten.Tree Ω} {K J ℓ d : ℕ} {Λ : Scale V}
  {N : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (N M)} {θ γ E : ℝ} {site : Fin K → V} {m : ℕ}
  {I : Option (Set V)} {U : Ω → Fin K → (Fin d → V) → ℝ} {α α' : Ω → ℝ}

/-- The two classes in the decomposition of a low tensor. The full sheet and all its
components have the same stop. -/
structure Parts (T : Schatten.Tree Ω) (fixed : ∀ M, ℕ → Fin (N M)) (γ E : ℝ)
    (site : Fin K → V) (m : ℕ) (Λ : Scale V) (ℓ : ℕ) (I : Option (Set V))
    (U : Ω → Fin K → (Fin d → V) → ℝ) (α α' : Ω → ℝ) (ι : Type) [Fintype ι] where
  row : Bool → ι → Ω → Matrix (Fin K) (Fin d → Slot V K) ℝ
  cost : Bool → ι → Ω → ℝ
  split : ∀ t ω, sheet site m (tag I t) (U ω) = ∑ i, row t i ω
  ready : ∀ t i, Ready T K fixed γ Fin.val (row t i) (cost t i)
  gain : ∀ i ω, NewGain (fine K Λ) (rankBase Λ) ℓ 4 (row false i ω) (cost false i ω) E
  total : ∀ t ω, ∑ i, cost t i ω ≤ if t then α' ω else α ω

theorem Parts.nonneg (P : Parts T fixed γ E site m Λ ℓ I U α α' ι) (t : Bool) (ω : Ω) :
    0 ≤ if t then α' ω else α ω :=
  (sum_nonneg fun i _ => (P.ready t i).nonneg ω).trans (P.total t ω)

theorem Parts.norm_le (P : Parts T fixed γ E site m Λ ℓ I U α α' ι) (t : Bool) (ω : Ω) :
    norm 4 (sheet site m (tag I t) (U ω)) ≤ if t then α' ω else α ω := by
  rw [P.split]
  exact (norm_sum_le (by norm_num) _ _).trans
    ((sum_le_sum fun i _ => (P.ready t i).bounded ω).trans (P.total t ω))

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem stream_level (site : Fin K → V) (m J : ℕ) (Λ : Scale V)
    (I : Option (Set V)) {G : Fin K → Entry V → C → ℝ} (hG : ∀ j, Symmetric (G j)) :
    Level fun j y a => stream site m J Λ I G (j,y) a := older_level site m J Λ I hG

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem adapted_stream (site : Fin K → V) (m J : ℕ) (Λ : Scale V)
    (I : Option (Set V)) {G : Ω → Fin K → Entry V → C → ℝ}
    (hG : ∀ j : Fin K, T.Known j.val fun ω => G ω j) :
    Adapted T K (fun p : Fin K × Old (Slot V K) (J+1) => p.1.val)
      (fun ω => stream site m J Λ I (G ω)) := by
  refine Cut.adapted_of_known fun p _ a => ?_
  exact (hG p.1).comp fun Y => rows site m (Fin.val : Fin (J+1) → ℕ) Λ I p.1 Y p.2 a

/-- Each low part is a single term of the divided drift. -/
theorem paid_step {A : ℝ} (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 6) : ∃ D, 0 < D ∧
    ∀ {Ω V C : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      {T : Schatten.Tree Ω} {K J ℓ : ℕ} {Λ : Scale V} {N : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (N M)}
      {θ γ E : ℝ}, Λ.A = A → RankPlan Λ J ℓ → 0 ≤ θ → θ ≤ 1 → ((d:ℝ)+3)/2 ≤ θ*E → γ ≤ 1/3 →
      ∀ (t : Bool) {X : Ω → Matrix (Fin K) (Fin d → Slot V K) ℝ}
        {H : Ω → Matrix (Fin K × Old (Slot V K) (J+1)) C ℝ} {α η : Ω → ℝ},
        Ready T K fixed γ Fin.val X α →
        Adapted T K (fun p : Fin K × Old (Slot V K) (J+1) => p.1.val) H →
        (∀ ω, norm 4 (H ω) ≤ η ω) → (∀ ω, Level fun j y c => H ω (j,y) c) →
        (∀ ω, NewGain (fine K Λ) (rankBase Λ) ℓ 4 (X ω) (α ω) E ∨
          FlowOn (fine K Λ) (rankBase Λ) ℓ (H ω) (η ω) (2*E)) →
        ∀ τ, Paid T K fixed θ (D * price Λ) γ τ 1
          (fun j ω => singleStep Λ d t (X ω) (H ω) j) (fun ω => α ω * η ω) := by
  obtain ⟨D,hD,h⟩ := Cut.drift_term_on hA d
  refine ⟨D,hD,fun {Ω V C} _ _ _ _ _ {T K J ℓ Λ N fixed θ γ E} hΛ hR hθ hθ1 hE hγ
    t {X H α η} hX hH hη hs hg τ => ?_⟩
  obtain ⟨S,hS,h₁,h₂⟩ := h (Λ := fine K Λ) hΛ ((hR.fine K).toRanks hd) hθ hθ1 hE hγ
    (choose d t) Fin.val hX.adapted hH hX.bounded hη hs hg hX.split
  refine Paid.weaken ?_ (mul_le_mul_of_nonneg_left (hR.price_le hd) hD.le)
  exact Cut.Term.Whole.paid (S := S) hS (fun j ω _ => (h₁ j ω).symm) fun ω => (h₂ ω).le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
