module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Matrix.Clip

/-! Pass from a masked table to a common subset of its slots, using the row and
column embeddings. The reverse direction uses zero padding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset Table.Partition

variable {J V : Type} [Fintype J] [DecidableEq J] [DecidableEq V]
  {D U : Finset V} {S : J → Finset V} {p c : ℝ} {s : J → Prop} [DecidablePred s]
  {F : (J → V) → ℝ}

theorem Cross.inside (hp : 1 < p) (h : Cross p (bend s (clip D S F)) c)
    (hu : U ⊆ D) (hs : ∀ a, U ⊆ S a) :
    Cross p (bend s (fun x : J → ↥U => F fun a => (x a).val)) c := by
  intro _
  let f := fun x : ↥U => (⟨x.val,hu x.property⟩ : ↥D)
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (Subtype.val : ↥D → V) h)
  refine Eq.mp (congrArg (fun M => Schatten.norm p (Matrix.of M) ≤ c) ?_)
    (h.part hp (f := fun x : {j // s j} → ↥U => f ∘ x) hf.comp_left
      (g := fun y : {j // ¬s j} → ↥U => f ∘ y) hf.comp_left)
  funext x y
  rw [bend,bend,clip,ite_eq_left]
  · refine congrArg F (funext fun a => ?_)
    dsimp only
    split_ifs <;> rfl
  · intro a
    split_ifs with ha
    · exact hs a (x ⟨a,ha⟩).property
    · exact hs a (y ⟨a,ha⟩).property

theorem Cross.pad (hp : 1 < p)
    (h : Cross p (bend s (fun x : J → ↥U => F fun a => (x a).val)) c)
    (hs : ∀ a, S a ⊆ U) :
    Cross p (bend s (clip D S F)) c := by
  intro _
  exact Cross.move hp s id Function.injective_id (fun a _ h => hs a h)
    (F := F) (G := F) (fun _ => rfl) h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
