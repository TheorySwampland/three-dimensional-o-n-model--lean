module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Component

/-! The positions and weights of one label and the splitting into fine and coarse choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

variable {f n : ℕ}

/-- The fine label has no shift. -/
def fineSet (S : Finset Site) : Finset Mark := S ×ˢ S ×ˢ {0}

/-- A coarse label carries a shift index. -/
def coarseSet (K : ℕ) (S : Finset Site) : Finset Mark := S ×ˢ S ×ˢ Icc (-(K:ℤ)) K

def choices (K : ℕ) (S : Fin f → Finset Site) (V : Fin n → Finset Site) :
    Tag f n → Finset Mark := Sum.elim (fun l => fineSet (S l)) (fun l => coarseSet K (V l))

def weight (H : Fin f → Site → Site → ℝ) (E : Fin n → Site → Site → ℝ) (a : ℤ → ℝ) :
    Tag f n → Mark → ℝ :=
  Sum.elim (fun l z => H l z.1 z.2.1) fun l z => E l z.1 z.2.1 * a z.2.2

/-- Independent assignments on a disjoint union. -/
theorem sum_tag (U : Fin f → Finset Mark) (V : Fin n → Finset Mark) (F : (Tag f n → Mark) → ℝ) :
    ∑ z ∈ Fintype.piFinset (Sum.elim U V), F z =
      ∑ x ∈ Fintype.piFinset U, ∑ y ∈ Fintype.piFinset V, F (Sum.elim x y) := by
  rw [← sum_product']
  refine sum_bij' (fun z _ => (fun l => z (.inl l), fun l => z (.inr l)))
    (fun p _ => Sum.elim p.1 p.2) ?_ ?_ ?_ (by intros; rfl) ?_
  · intro z hz
    have h := Fintype.mem_piFinset.1 hz
    exact mem_product.2 ⟨Fintype.mem_piFinset.2 fun l => h (.inl l),
      Fintype.mem_piFinset.2 fun l => h (.inr l)⟩
  · intro p hp
    exact Fintype.mem_piFinset.2 fun l => by
      cases l with
      | inl i => exact Fintype.mem_piFinset.1 (mem_product.1 hp).1 i
      | inr i => exact Fintype.mem_piFinset.1 (mem_product.1 hp).2 i
  · intro z _
    funext l
    cases l <;> rfl
  · intro z _
    exact congrArg F (funext fun l => by cases l <;> rfl)

theorem sum_fine (S : Fin f → Finset Site) (F : (Fin f → Mark) → ℝ) :
    ∑ z ∈ Fintype.piFinset (fun l => fineSet (S l)), F z =
      ∑ x ∈ Fintype.piFinset S, ∑ y ∈ Fintype.piFinset S, F (fun l => (x l,y l,0)) := by
  rw [← sum_product']
  refine sum_bij' (fun z _ => (fun l => (z l).1, fun l => (z l).2.1))
    (fun p _ => fun l => (p.1 l,p.2 l,0)) ?_ ?_ ?_ (by intros; rfl) ?_
  · intro z hz
    have h := Fintype.mem_piFinset.1 hz
    exact mem_product.2 ⟨Fintype.mem_piFinset.2 fun l => (mem_product.1 (h l)).1,
      Fintype.mem_piFinset.2 fun l => (mem_product.1 (mem_product.1 (h l)).2).1⟩
  · intro p hp
    exact Fintype.mem_piFinset.2 fun l => mem_product.2
      ⟨Fintype.mem_piFinset.1 (mem_product.1 hp).1 l, mem_product.2
        ⟨Fintype.mem_piFinset.1 (mem_product.1 hp).2 l, mem_singleton_self _⟩⟩
  · intro z hz
    funext l
    have h := mem_singleton.1 (mem_product.1 (mem_product.1 (Fintype.mem_piFinset.1 hz l)).2).2
    exact Prod.ext rfl (Prod.ext rfl h.symm)
  · intro z hz
    refine congrArg F (funext fun l => Prod.ext rfl (Prod.ext rfl ?_))
    exact mem_singleton.1 (mem_product.1 (mem_product.1 (Fintype.mem_piFinset.1 hz l)).2).2

theorem sum_coarse (K : ℕ) (S : Finset Site) (F : Mark → ℝ) :
    ∑ z ∈ coarseSet K S, F z =
      ∑ x ∈ S, ∑ y ∈ S, ∑ m ∈ Icc (-(K:ℤ)) K, F (x,y,m) := by
  simp only [coarseSet, sum_product]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
