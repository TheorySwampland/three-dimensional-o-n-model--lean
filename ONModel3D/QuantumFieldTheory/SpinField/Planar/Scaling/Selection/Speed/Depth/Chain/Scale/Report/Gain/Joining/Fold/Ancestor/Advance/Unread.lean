module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Reveals
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Sheet.Statement

/-! A coarse cell outside the omitted cube sees only the corresponding fine exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine le_combine child child_mem index_iff extract)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table kernel)
open Marginal
open Exterior (read)

variable {A : Type} [Fintype A] {m N n k r : ℕ}
    {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)

include hc in
theorem unread (n N : ℕ) :
    K.support (box N \ box n) ⊆ box (combine N m) \ box n := by
  intro x hx
  obtain ⟨i,hi,hw⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
  let d := Meet.Terminal.cell hc ⟨j,hj⟩
  change child m i d ∈ _
  refine mem_sdiff.mpr ⟨index_iff.mp ?_,fun hx => (mem_sdiff.mp hi).2 ?_⟩
  · rw [Block.mem_tile.mp (child_mem m i d)]
    exact (mem_sdiff.mp hi).1
  have he := index_iff.mpr (Critical.Cut.box_subset (le_combine n m) hx)
  rwa [Block.mem_tile.mp (child_mem m i d)] at he

omit [Fintype A] in
theorem reveals (hn : n ≤ N/4) :
    Correction.Reveals (read (box n) : Word A N → _) := by
  intro x y h i hi
  exact congrFun h ⟨i.val,mem_sdiff.mpr ⟨i.property,fun hh =>
    hi (Critical.Cut.box_subset hn hh)⟩⟩

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} (hp : ∀ S x, 0 < entries p S x)

theorem outer_shield [Nonempty A] (n N : ℕ) :
    Avoids (Sheet.law hc hp N).mass Prod.fst
      (read (box n) ∘ Prod.fst) (read (box n) ∘ Prod.snd) :=
  avoids_block (table p hp (box (combine N m))) (Meet.Terminal.support hc N)
    sdiff_subset sdiff_subset (unread hc n N)

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
