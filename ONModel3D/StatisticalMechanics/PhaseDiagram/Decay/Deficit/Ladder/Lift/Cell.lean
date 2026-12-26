module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Band
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Reply

/-! The first-slot mark controls every slot of an unmarked low matrix. The same identity
holds for the static and moving pieces separately. See positive/insert.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale)

open scoped Classical
variable {V O : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
  {K d : ℕ} [NeZero d] {X Y : Option (Set V) → Matrix O (Fin d → Slot V K) ℝ}

/-- A symmetric column matrix, together with its first-slot marks. -/

structure MarkedColumns (X : Option (Set V) → Matrix O (Fin d → Slot V K) ℝ) : Prop where
  swap : ∀ o (z : Fin d → Slot V K) a, X none o (z ∘ Equiv.swap 0 a) = X none o z
  mark : ∀ I o z, X (some I) o z = if (sites z 0) ∈ I then X none o z else 0

omit [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] in
theorem MarkedColumns.sub (hX : MarkedColumns X) (hY : MarkedColumns Y) :
    MarkedColumns fun I => X I - Y I := by
  constructor
  · intro o z a; simp only [Matrix.sub_apply,hX.swap,hY.swap]
  · intro I o z; simp only [Matrix.sub_apply,hX.mark,hY.mark]; split_ifs <;> simp

omit [Fintype V] in
theorem marked_sheet (site : Fin K → V) (m : ℕ) {U : Fin K → (Fin d → V) → ℝ}
    (h : ∀ j z a, U j (z ∘ Equiv.swap 0 a) = U j z) :
    MarkedColumns fun I => sheet site m I U := by
  constructor
  · intro o z a
    have h₁ : sites (z ∘ Equiv.swap 0 a) = sites z ∘ Equiv.swap 0 a := rfl
    simp only [sheet,of_apply,tagged,kernel,marked_test,test,Option.elim_none,ite_true,
      liveWeight_perm,h₁,h]
  · intro I o z
    simp only [sheet,of_apply,tagged,marked_test,test,Option.elim_none,Option.elim_some,ite_true]

theorem MarkedColumns.norm_cell (hX : MarkedColumns X) (Λ : Scale V) {p : ℝ} (hp : 1 ≤ p)
    (k : ℕ) (a : Fin d) (c : ℕ) :
    norm p (columnPart (Insert.cell (fine K Λ) k a) c (X none)) =
      norm p (X (some (zone Λ k c))) := by
  let e := Equiv.arrowCongr (Equiv.swap (0 : Fin d) a) (Equiv.refl (Slot V K))
  have h₁ : columnPart (Insert.cell (fine K Λ) k a) c (X none) =
      (X (some (zone Λ k c))).submatrix id e := by
    ext o z
    have he : e z = z ∘ Equiv.swap (0 : Fin d) a := rfl
    rw [columnPart_apply,submatrix_apply,hX.mark,he,hX.swap]
    have h₂ : sites (z ∘ Equiv.swap 0 a) 0 ∈ zone Λ k c ↔ Insert.cell (fine K Λ) k a z = c := by
      simp only [sites,Function.comp_apply,Equiv.swap_apply_left]
      exact Iff.rfl
    split_ifs <;> first | rfl | tauto
  rw [h₁,← Schatten.norm_transpose hp,transpose_submatrix,Insert.norm_rows,Schatten.norm_transpose hp]

/-- The new-slot gain from bounds on all first-slot cells. -/
theorem MarkedColumns.newGain (hX : MarkedColumns X) {Λ : Scale V} {J ℓ : ℕ} (hr : RankPlan Λ J ℓ)
    (hd : d ≤ 6) {θ α p e : ℝ} (hp : 1 < p) (hθ : 0 ≤ θ) (he : e ≤ Λ.A/2 * θ)
    (h₀ : norm p (X none) ≤ α) (h : ∀ k, 2^k ≤ Λ.T+1 → ∀ c < 2^k,
      norm p (X (some (zone Λ k c))) ≤ α * (((1:ℝ)/2)^k)^θ) :
    Insert.NewGain (fine K Λ) (rankBase Λ) ℓ p (X none) (2 * 4^θ * α) e := by
  refine Insert.newGain_of_cell hp ((hr.fine K).toRanks hd) hθ he hr.scale h₀ fun k hk a c => ?_
  by_cases hc : c < 2^k
  · rw [hX.norm_cell Λ hp.le]
    exact h k hk c hc
  · have h₁ : columnPart (Insert.cell (fine K Λ) k a) c (X none) = 0 := by
      ext o z
      have h₂ : Insert.cell (fine K Λ) k a z ≠ c := fun h₂ => hc
        (h₂ ▸ Insert.dyadic_lt ((fine K Λ).height_le (z a)))
      rw [columnPart_apply,ite_eq_right h₂]; rfl
    rw [h₁,Schatten.norm_zero hp]
    exact mul_nonneg ((norm_nonneg _ _).trans h₀) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
