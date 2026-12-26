module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Active

/-! Restricting a symmetric old table at a chosen slot. Move the slot to the front, then
apply the ordinary first-slot mark. Rows of lower order are omitted. See positive/insert.md,
the gain on windows of the old slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale Old Level Active oldLabel)

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {K J n r : ℕ} (site : Fin K → V) (m : ℕ) (Λ : Scale V)

/-- The mark corresponding to an old window label. -/
def band (w t : ℕ) : Set V := {x | Λ.height x / w + 1 = t}

/-- Bring slot `s` to the front if it exists. -/
def first (s r : ℕ) : Equiv.Perm (Fin r) :=
  if hs : s < r then Equiv.swap ⟨0,by omega⟩ ⟨s,hs⟩ else Equiv.refl _

theorem first_zero {s : ℕ} (hs : s < r) : first s r ⟨0,by omega⟩ = ⟨s,hs⟩ := by
  rw [first,dite_eq_left hs,Equiv.swap_apply_left]

/-- A permutation of the independent endpoints, preserving the order of the table. -/
def move (s : ℕ) : Equiv.Perm (Old (Slot V K) n) where
  toFun p := ⟨p.1,p.2 ∘ first s p.1.val⟩
  invFun p := ⟨p.1,p.2 ∘ (first s p.1.val).symm⟩
  left_inv p := by simp [Function.comp_def]
  right_inv p := by simp [Function.comp_def]

/-- Full symmetry in the row slots. -/
def Symmetric (F : Entry V → C → ℝ) : Prop :=
  ∀ (r : ℕ) (π : Equiv.Perm (Fin r)) (z : Fin r → V) c, F ⟨r,z ∘ π⟩ c = F ⟨r,z⟩ c

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem rows_level (J : ℕ) (I : Option (Set V)) (j : Fin K) {F : Entry V → C → ℝ}
    (hF : Symmetric F) :
    Level (fun _ : Unit => rows site m (Fin.val : Fin (J+1) → ℕ) Λ I j F) := by
  intro _ r z c a
  let π := Equiv.swap (Insert.target c) c
  have h₁ : sites (z ∘ π) = sites z ∘ π := rfl
  have h₂ : Marked I (sites (z ∘ π)) ↔ Marked I (sites z) := by
    rcases I with _ | I
    · exact Iff.rfl
    · change (∃ h, sites (z ∘ π) ⟨0,h⟩ ∈ I) ↔ ∃ h, sites z ⟨0,h⟩ ∈ I
      simp only [h₁,Function.comp_apply,π,Insert.swap_target_zero]
  have h₃ : (label (z ∘ π)).1 = ⟨r.val,sites z ∘ π⟩ := rfl
  have h₄ : (label z).1 = ⟨r.val,sites z⟩ := rfl
  change rows site m _ Λ I j F ⟨r,z ∘ π⟩ a = rows site m _ Λ I j F ⟨r,z⟩ a
  simp only [rows,of_apply,h₃,h₄,liveWeight_perm,hF _,h₁,scale_perm]
  by_cases h : Marked I (sites z) <;> simp [h,h₂]

omit [Fintype V] [Fintype C] [DecidableEq C] [DecidableEq V] in
theorem marked_move (w : ℕ) (s : Fin 2) (t : Fin ((fine K Λ).T / w + 4)) (z : Fin r → Slot V K)
    (hs : s.val < r) :
    Marked (some (band Λ w t)) (sites (z ∘ first s.val r)) ↔
      (fine K Λ).height (z ⟨s.val,hs⟩) / w + 1 = t.val := by
  change (∃ h, sites (z ∘ first s.val r) ⟨0,h⟩ ∈ band Λ w t) ↔ _
  simp only [sites,Function.comp_apply,first_zero hs,band,Set.mem_ofPred_eq]
  exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨by omega,h⟩⟩

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem old_part (J : ℕ) (j : Fin K) {F : Entry V → C → ℝ} (hF : Symmetric F)
    (w : ℕ) (s : Fin 2) (t : Fin ((fine K Λ).T / w + 4)) (ht : Active (fine K Λ) w t) :
    rowPart (oldLabel (fine K Λ) w s) t (old site m J Λ j F) =
      rowPart (fun p : Old (Slot V K) (J+1) => decide (s.val < p.1.val)) true
        ((rows site m Fin.val Λ (some (band Λ w t)) j F).submatrix (move s.val) id) := by
  ext ⟨r,z⟩ c
  let π := first s.val r.val
  have h₁ : sites (z ∘ π) = sites z ∘ π := rfl
  have h₂ : (label (z ∘ π)).1 = ⟨r.val,sites z ∘ π⟩ := rfl
  have h₃ : (label z).1 = ⟨r.val,sites z⟩ := rfl
  have h₄ : Marked none (sites z) := trivial
  simp only [rowPart_apply,decide_eq_true_eq]
  by_cases hs : s.val < r.val
  · rw [ite_eq_left hs]
    have h₅ : oldLabel (fine K Λ) w s ⟨r,z⟩ = t ↔
        Marked (some (band Λ w t)) (sites (z ∘ π)) := by
      rw [marked_move _ _ _ _ _ hs,oldLabel,dite_eq_left hs]
      exact Fin.val_inj.symm
    change (if _ then old site m J Λ j F ⟨r,z⟩ c else 0) =
      rows site m _ Λ (some (band Λ w t)) j F ⟨r,z ∘ π⟩ c
    simp only [old,rows,of_apply,h₄,ite_true,liveWeight_perm,h₂,h₃,hF _]
    split_ifs with hx hy hy
    · rw [h₁,scale_perm]
    · exact (hy (h₅.mp hx)).elim
    · exact (hx (h₅.mpr hy)).elim
    · rfl
  · have h₅ : oldLabel (fine K Λ) w s ⟨r,z⟩ ≠ t := fun he => hs
      ((Insert.old_active (fine K Λ) w s ⟨r,z⟩).mp (he.symm ▸ ht))
    rw [ite_eq_right h₅,ite_eq_right hs]

theorem norm_old_part (J : ℕ) (j : Fin K) {F : Entry V → C → ℝ} (hF : Symmetric F)
    (w : ℕ) (s : Fin 2) (t : Fin ((fine K Λ).T / w + 4)) (ht : Active (fine K Λ) w t) :
    norm 4 (rowPart (oldLabel (fine K Λ) w s) t (old site m J Λ j F)) ≤
      norm 4 (cellRows site m J Λ (some (band Λ w t)) j F) := by
  rw [old_part site m Λ J j hF w s t ht]
  refine (norm_rowPart_le _ _ _).trans ?_
  rw [Insert.norm_rows,rows_old]
  exact (norm_mul_le_top (by norm_num) _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _ _) (top_old _ _ _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
