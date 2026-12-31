module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Retarget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile.Output

/-! The seed transition acts on a single letter that already contains
the whole microscopic block. Pull the same record back to a width-one
cell without introducing a second copy of the hidden letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset Reference Carrier.Balance
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine grid group child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

namespace History

variable {F A U : Type}

def single (w : Word F 0) := w (origin 0)

theorem single_injective : Function.Injective (single (F := F)) := by
  intro x y he
  funext i
  have h₀ : i = origin 0 := by
    apply Subtype.ext
    change i.val = 0
    exact norm_le_zero_iff.mp (by simpa using Critical.mem_box_norm.mp i.property)
  rw [h₀]
  exact he

def initial (l : List (Stage (F × U))) :=
  l.map fun s => s.pull (Prod.map (single (F := F)) id)

theorem Disclosure.initial {l : List (Stage (F × U))} {b : U → A}
    (h : Disclosure (b ∘ Prod.snd) l) :
    Disclosure (b ∘ Prod.snd) (History.initial l) := by
  let f : Word F 0 × U → F × U := Prod.map single id
  refine ⟨ordered_pull _ _ f h.order,?_⟩
  intro x y he
  have hz := h.full _ _ ((known_pull _ l f x y).mp he)
  exact Prod.ext (single_injective (congrArg Prod.fst hz)) (show (f x).2 = (f y).2 from congrArg Prod.snd hz)

end History

namespace Tile

variable {F A : Type} [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters F} {q : Letters A} {H : F → Law A}

theorem of_single (hp : ∀ S y, 0 < entries p S y) (hq : ∀ S y, 0 < entries q S y)
    (ho : entries q = Trace.outputTable p H) :
    Reports hp hq (H ∘ History.single) := by
  intro n
  ext y
  rw [Law.bind_mass,← (block_image p hp 0 n).mean]
  change _ = entries q (box n) y
  rw [ho,Trace.outputTable]
  have h : box n ⊆ box (combine n 0) := Critical.Cut.box_subset (by simp [combine,width])
  refine Eq.trans ?_ (Trace.entries_project p h (fun x => ∏ i, (H (x i)).mass (y i)))
  refine sum_congr rfl fun x _ => congrArg (entries p (box (combine n 0)) x * ·) ?_
  change (∏ i, (H (x (grid n 0 (i,History.origin 0)))).mass (y i)) = _
  refine prod_congr rfl fun i _ => ?_
  have he : grid n 0 (i,History.origin 0) = ⟨i.val,h i.property⟩ := by
    refine Subtype.ext ?_
    change width 0 • i.val + (0 : Site) = i.val
    simp [width]
  rw [he]
  rfl

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
