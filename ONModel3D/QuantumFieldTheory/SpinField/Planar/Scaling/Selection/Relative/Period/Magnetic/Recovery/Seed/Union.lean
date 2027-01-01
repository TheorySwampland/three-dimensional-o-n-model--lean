module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Read

/-! Expand a central insertion over its own assignments when all exterior letters are disjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Finset
open scoped Classical


open StatisticalMechanics (move moveIndex)
open Meet.Reading (project)

variable {A : Type} {D E : Finset Site} {y : Site}

def parts (h : Disjoint E (StatisticalMechanics.move y D)) : (↥D ⊕ ↥E) ≃ ↥(E ∪ StatisticalMechanics.move y D) :=
  (Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.refl _) (moveIndex y D)).trans
    ((Equiv.Set.union (Finset.disjoint_coe.mpr h)).symm.trans
      (Set.equivOfEq (Finset.coe_union _ _).symm)))

theorem parts_left (h : Disjoint E (StatisticalMechanics.move y D)) (i : ↥D) :
    (parts h (.inl i)).val = y + i.val := rfl

theorem parts_right (h : Disjoint E (StatisticalMechanics.move y D)) (i : ↥E) :
    (parts h (.inr i)).val = i.val := rfl

def joined (h : Disjoint E (StatisticalMechanics.move y D)) (w : ↥D → A) (z : ↥E → A) :=
  Sum.elim w z ∘ (parts h).symm

theorem joined_left (h : Disjoint E (StatisticalMechanics.move y D)) (w : ↥D → A) (z : ↥E → A) (i : ↥D) :
    joined h w z (parts h (.inl i)) = w i := by simp [joined]

theorem joined_right (h : Disjoint E (StatisticalMechanics.move y D)) (w : ↥D → A) (z : ↥E → A) (i : ↥E) :
    joined h w z (parts h (.inr i)) = z i := by simp [joined]

theorem disjoint_zero (h : Disjoint D E) : Disjoint E (StatisticalMechanics.move 0 D) := by
  have he : StatisticalMechanics.move 0 D = D := by
    ext i
    simp
  rw [he]
  exact h.symm

variable {J : Type} [CommRing J] [Fintype A]

theorem insert_disjoint (h : Disjoint E (StatisticalMechanics.move y D)) (q : Letter.Pattern A → J)
    (g : (↥D → A) → J) (z : ↥E → A) :
    insertAt q g y ⟨E,z⟩ =
      ∑ w, g w * q ⟨E ∪ StatisticalMechanics.move y D,joined h w z⟩ := by
  have he (w : ↥D → A) :
      Meet.Reading.project (show StatisticalMechanics.move y D ⊆ E ∪ StatisticalMechanics.move y D from subset_union_right) (joined h w z) ∘
        moveIndex y D = w := funext (joined_left h w z)
  unfold insertAt sumOn
  dsimp only
  symm
  refine sum_bij (fun w _ => joined h w z) ?_ ?_ ?_ ?_
  · exact fun w _ => mem_filter.mpr ⟨mem_univ _,funext (joined_right h w z)⟩
  · intro w _ v _ hv
    rw [← he w,hv,he]
  · intro x hx
    let w := fun i => x (parts h (.inl i))
    refine ⟨w,mem_univ _,(parts h).surjective.injective_comp_right ?_⟩
    funext i
    cases i with
    | inl i => exact joined_left h w z i
    | inr i => exact (joined_right h w z i).trans (congrFun (mem_filter.mp hx).2 i).symm
  · intro w _
    rw [he w]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
