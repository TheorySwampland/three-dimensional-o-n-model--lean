module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Nodes


/-! A valid ordinary configuration is recovered from its finite node set, up to permutation. Reindexing can keep an additional insertion at the head fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {A B : ℝ} {w t : Family}


def Reorders (w t : Family) : Prop :=
  ∃ e : Fin w.1 ≃ Fin t.1, ∀ i, w.2 i = t.2 (e i)

theorem reorders (h : Fit F) (hw : Valid F w) (ht : Valid F t)
    (he : nodes w = nodes t) : Reorders w t := by
  have h₁ := Mark.Tree.injective h.one F.ratio_ge hw.1
  have h₂ := Mark.Tree.injective h.one F.ratio_ge ht.1
  have ht₀ (i : Fin w.1) : ∃ j : Fin t.1, t.2 j = w.2 i := by
    rw [← mem_nodes,← he]
    exact mem_nodes.mpr ⟨i,rfl⟩
  choose f hf using ht₀
  have hh : Function.Bijective f := by
    constructor
    · exact fun i j hij => h₁ ((hf i).symm.trans ((congrArg t.2 hij).trans (hf j)))
    intro j
    have hm : t.2 j ∈ nodes w := he.symm ▸ mem_nodes.mpr ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := mem_nodes.mp hm
    exact ⟨i,h₂ ((hf i).trans hi)⟩
  exact ⟨Equiv.ofBijective f hh,fun i => (hf i).symm⟩

theorem Reorders.size (h : Reorders w t) : w.1 = t.1 := by
  obtain ⟨e,_⟩ := h
  simpa only [Fintype.card_fin] using Fintype.card_congr e

theorem Reorders.forall (h : Reorders w t) (p : Item → Prop) :
    (∀ i, p (w.2 i)) ↔ ∀ i, p (t.2 i) := by
  obtain ⟨e,he⟩ := h
  constructor
  · intro hp j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [← he]
    exact hp i
  exact fun hp i => by rw [he]; exact hp _

variable {k : ℕ}

def keep (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k+1)) where
  toFun := Fin.cons 0 (fun i => (σ i).succ)
  invFun := Fin.cons 0 (fun i => (σ.symm i).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

theorem cons {E : Type} (a : E) (f : Fin k → E) (σ : Equiv.Perm (Fin k)) :
    (Fin.cons a (f ∘ σ) : Fin (k+1) → E) =
      (Fin.cons a f : Fin (k+1) → E) ∘ keep σ := by
  funext i
  cases i using Fin.cases <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word
end
