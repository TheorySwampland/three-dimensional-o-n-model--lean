module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Window

/-! The two low factors may be chosen independently in the splitting. There are three
possible positions of the original mark. See positive/insert.md, (5), (7) and (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale Old Full Pick Level NewGain RowOn)

variable {V C Ω ι : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype Ω] [Fintype ι] {T : Schatten.Tree Ω} {K J ℓ d : ℕ} {Λ : Scale V}
  {N : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (N M)} {γ E : ℝ} {site : Fin K → V} {m : ℕ}
  {I : Option (Set V)} {U : Ω → Fin K → (Fin d → V) → ℝ} {α α' η η' : Ω → ℝ}
  (P : Parts T fixed γ E site m Λ ℓ I U α α' ι)

/-- The extra gain on the static cubic kernel is only needed for the double insertion. -/
def Parts.Twin : Prop :=
  (∀ i ω, NewGain (fine K Λ) (rankBase Λ) ℓ 4 (P.row false i ω) (P.cost false i ω)
      (E + 3*Λ.A/16) ∨
    NewGain (fine K Λ) (rankBase Λ) ℓ 2 (P.row false i ω) (P.cost false i ω) (4*E)) ∧
  ∀ i ω, NewGain (fine K Λ) (rankBase Λ) ℓ 4 (P.row true i ω) (P.cost true i ω)
      (E + 3*Λ.A/16) ∨
    norm 2 (P.row true i ω) ≤ P.cost true i ω

theorem Parts.Twin.paired {P : Parts T fixed γ E site m Λ ℓ I U α α' ι} (h : P.Twin)
    (t u : Bool) (i : ι) (ω : Ω)
    {G : Fin K → Entry V → C → ℝ} (hG : ∀ j, Symmetric (G j))
    {a b : ℝ} (hB : ∀ j : Fin K, Bands Λ ℓ (fun I => cellRows site m J Λ I j (G j)) a E) :
    Paired (fine K Λ) (rankBase Λ) ℓ (P.row (t && u) i ω) (older site m J Λ (tag I (!t)) G)
      (P.cost (t && u) i ω) (if t then a else b) E := by
  by_cases h₁ : (t && u) = true
  · obtain ⟨rfl,rfl⟩ := Bool.and_eq_true _ _ |>.mp h₁
    exact (h.2 i ω).imp_right fun h₂ => .inr
      ⟨h₂,fun j => rowOn_of_bands site m Λ J j (hG j) (hB j)⟩
  · rw [Bool.eq_false_iff.mpr h₁]
    exact (h.1 i ω).imp_right .inl

/-- The degree-`2d` coefficient of the square of a homogeneous kernel. -/
def square (u : (Fin d → V) → ℝ) (x : Fin (d+d) → V) : ℝ :=
  ∑ S : Pick d d, u (S.split x).1 * u (S.split x).2

/-- A double step with two chosen parts. -/
def Parts.double [NeZero d] [NeZero (d+d)] (J : ℕ) (G : Ω → Fin K → Entry V → C → ℝ)
    (t : Bool) (S : Pick d d) (i i' : ι) (j : Fin K) (ω : Ω) :
    Matrix (Full (Slot V K) (d+d) (J+1)) C ℝ :=
  doubleStep Λ d t S (P.row (t && takes S) i ω) (P.row (t && !takes S) i' ω)
    (older site m J Λ (tag I (!t)) (G ω)) j

omit [Fintype C] [DecidableEq C] in
theorem Parts.double_eq [NeZero d] [NeZero (d+d)] (J : ℕ)
    {G F : Ω → Fin K → Entry V → C → ℝ} {j : Fin K} {ω : Ω}
    (h : Adds (square (U ω j)) (G ω j) (F ω j)) :
    cellRows site m J Λ I j (F ω j) =
      (out site m J (d+d))ᵀ * ∑ t, ∑ S, ∑ i, ∑ k, P.double J G t S i k j ω := by
  rw [cell_select site m J Λ I j h]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  unfold square
  rw [← rows_old,funext (tagged_twin site m j (tag I t) (U ω j)),select_sum]
  refine sum_congr rfl fun S _ => ?_
  have h₁ (x : Bool) : tag (tag I t) x = tag I (t && x) := by cases x <;> cases t <;> rfl
  rw [h₁,h₁]
  change select Λ (d+d) t (fun x => sheet site m (tag I (t && takes S)) (U ω) j (S.split x).1 *
    sheet site m (tag I (t && !takes S)) (U ω) j (S.split x).2)
    (older site m J Λ (tag I (!t)) (G ω) j) = _
  rw [P.split,P.split]
  unfold double
  rw [← doubleStep_sum,doubleStep_eq]

/-- The sum of the costs with both low factors split. -/
theorem Parts.double_total [NeZero d] (hη : ∀ ω, 0 ≤ η ω) (hη' : ∀ ω, 0 ≤ η' ω) (ω : Ω) :
    (∑ t : Bool, ∑ S : Pick d d, ∑ i, ∑ k, P.cost (t && takes S) i ω *
      P.cost (t && !takes S) k ω * (2 * (if t then η ω else η' ω))) ≤
      Fintype.card (Pick d d) * (α ω * α ω * (2 * η' ω) + α ω * α' ω * (2 * η ω)) := by
  have h₁ (t u : Bool) (c : ℝ) (hc : 0 ≤ c) :
      ∑ i, ∑ k, P.cost t i ω * P.cost u k ω * (2 * c) ≤
        (if t then α' ω else α ω) * (if u then α' ω else α ω) * (2 * c) := by
    simp only [← sum_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (P.total t ω) (P.total u ω) (sum_nonneg fun k _ => (P.ready u k).nonneg ω)
        (P.nonneg t ω)) (by positivity)
  rw [sum_comm]
  refine le_trans (b := ∑ _S : Pick d d, (α ω * α ω * (2 * η' ω) + α ω * α' ω * (2 * η ω)))
    (sum_le_sum fun S _ => ?_) ?_
  · rw [Fintype.sum_bool,add_comm]
    refine add_le_add (h₁ false false _ (hη' ω)) ?_
    cases takes S
    · exact h₁ false true _ (hη ω)
    · exact (h₁ true false _ (hη ω)).trans_eq (by simp only [Bool.false_eq_true,ite_true,ite_false]; ring)
  · rw [sum_const,card_univ,nsmul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
