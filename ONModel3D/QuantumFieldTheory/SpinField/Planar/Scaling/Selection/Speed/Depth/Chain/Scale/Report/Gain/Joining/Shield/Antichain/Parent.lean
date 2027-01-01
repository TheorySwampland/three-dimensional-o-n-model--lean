module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Register

/-! Charge a stopped child at the parent where isolation is tested. Two children with the same parent pay at most once at that level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop

open Finset Reference
open scoped Classical
open Shield.Zoom (Cluster)
open Physical.Ancestor (names)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Shield.Frontier.Letter (Register)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m k j n ℓ l N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

def parentRegister (A : Finset L.Index) : Register Site where
  stops j := (sites A j).image (index 0 m)
  old j := (rolling A j).image (index 0 m)
  added _ := ∅
  parent _ := index 0 m
  empty := by rw [rolling,image_empty]
  step j := by
    ext x
    simp only [rolling,mem_image,mem_union,notMem_empty,or_false]
    grind

theorem parent_price (A : Finset L.Index) (n : ℕ) :
    (parentRegister A).count n 0 ≤ A.card := by
  refine le_trans ?_ (price A n)
  rw [Register.first,Register.first]
  exact sum_le_sum fun _ _ => card_image_le

variable {P : Finset Site} {R : Register Site}

structure Tracks (A : Finset L.Index) (j : ℕ) (R : Register Site) (P : Finset Site) : Prop where
  stops : ∀ i, R.stops i = (sites A i).image (index 0 m)
  parent : ∀ i, R.parent i = index 0 m
  old : R.old j = P.image (index 0 m)

theorem tracks (A : Finset L.Index) : Tracks A 0 (parentRegister A) ∅ :=
  ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem Tracks.current (h : Tracks A j R P) :
    R.current j = (P ∪ sites A j).image (index 0 m) := by
  rw [Register.current,h.old,h.stops]
  ext y
  simp only [mem_image,mem_union]
  grind

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
