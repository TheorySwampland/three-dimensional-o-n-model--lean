module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Guard

/-! A stage and the subset revealing that stage determine a physical
prefix mask. Omitting the stage keeps only the coarse letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter
open Joining.Shield.Frontier.Letter.Physical (daughter Closed)
open Joining.Shield.Layer (Target Mask Below)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile index_mem)
open Recovery.Layer.Band.Tree (child child_mem extent combine grid child_child offset index_iff)
open scoped Classical

variable {m i k n N : ℕ} {L R : Layout m} {z : Site}

open History (Stage grade)
open Joining.Shield.Layer.Sensor (parent)
open Joining.Shield.Layer (selectedPrefix)
open Joining.Shield.Frontier.Letter.Physical (feed_zero feed_succ extract)
open Recovery.Letter (Word)
variable {B U : Type} {b : U → B} {s : List (Stage (Word B m × U))}
    {h : L.Area n N} {Q : Ports (L.State B U)} {a : Mask s.length}

open History (atIndex Disclosure before_iff)

def plain (n : ℕ) : Mask n := ⟨none,∅⟩
def graded (i : Fin n) (S : Finset Site) : Mask n := ⟨some i,S⟩

theorem plain_iff (z : ↥L.nodes) (x y : L.State B U) :
    selectedPrefix b s (plain _) z x y ↔ b (x (.inr z)) = b (y (.inr z)) := by
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  rintro i ⟨u,hu,_⟩
  cases hu

theorem graded_iff (hs : Disclosure (b ∘ Prod.snd) s) (i : Fin s.length)
    (S : Finset Site) (z : ↥L.nodes) (x y : L.State B U) :
    selectedPrefix b s (graded i S) z x y ↔
      Passage.Cover.selected (atIndex s i) S z.val.2 (parent b z x) (parent b z y) := by
  rw [Passage.Cover.selected,before_iff hs.order,← History.grade_eq]
  constructor
  · rintro ⟨hb,hg⟩
    exact ⟨⟨hb,fun j hj => hg j ⟨i,rfl,Or.inl hj⟩⟩,
      fun hz => hg i ⟨i,rfl,Or.inr ⟨rfl,hz⟩⟩⟩
  rintro ⟨⟨hb,he⟩,hg⟩
  refine ⟨hb,?_⟩
  rintro j ⟨u,hu,hj⟩
  have hui : i = u := Option.some.inj hu
  subst u
  rcases hj with hj|⟨rfl,hz⟩
  · exact he j hj
  exact hg hz

variable [Nonempty U]

theorem Located.terminal
    (hf : ∀ x y z, h.Equal z x y → Q.all z x y)
    (he : ∀ x y z, Q.visible z x y ↔ b (L.atom n x z) = b (L.atom n y z))
    (hk : Q.visible = Q.kept) : Located h b s (plain _) Q := by
  refine ⟨hf,?_,?_⟩
  · intro x y z hz hv
    rw [plain_iff]
    have ht := (he x y z).mp hv
    rw [L.atom_eq _ (h.root hz),L.atom_eq _ (h.root hz)] at ht
    exact ht
  intro x y z hz hv
  rw [← hk,he,L.atom_eq _ (h.root hz),L.atom_eq _ (h.root hz)]
  exact (plain_iff _ _ _).mp hv

theorem stage_index {X : Type} {u : Stage X} {w : List (Stage X)}
    (hu : u ∈ w) : ∃ i : Fin w.length, atIndex w i = u := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
  exact ⟨i.rev,by rw [atIndex,Fin.rev_rev]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
