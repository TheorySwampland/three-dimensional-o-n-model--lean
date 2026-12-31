module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Pins

/-! When the daughter support contains its physical tile, every enlarged
node contains the union of all its tiles. This also treats the rim sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset MeasureTheory Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (child combine iterate iterate_read push)
open UniqueCFT.Report (Law)
open StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B]
    {m i k ℓ : ℕ} {L R : Layout m} {H : Word B m → Law B}
    {r : Rows L B} {v : Rows R B} {z : Site} {P : Sensor B 0 ℓ}

open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (index tile center width)
open Recovery.Layer.Band.Tree (extent tile_combine combine_assoc)
open StatisticalMechanics

namespace Pins

theorem covers {z w : Site} (hw : w ∈ tile 0 (combine m ℓ) z) :
    ∃ d, w ∈ tile 0 ℓ (child m z d) := by
  rw [tile_combine,Block.mem_ball] at hw
  have hd : index 0 ℓ w - width m • z ∈ box m := by
    rw [← mem_move (width m • z),add_sub_cancel]
    exact hw
  exact ⟨⟨_,hd⟩,Block.mem_tile.mpr (add_sub_cancel _ _).symm⟩

inductive Tiled (S : Pins R) (ℓ : ℕ) : ℕ → Site → Prop
  | leaf {z : Site} (hz : z ∈ R.leaf)
      (h : ∀ d, tile 0 ℓ (child m z d) ⊆ S (⟨z,hz⟩,d)) : Tiled S ℓ 0 z
  | parent {i : ℕ} {z : Site} (hd : ∀ d, R.down i z d = child m z d)
      (hc : ∀ d, Tiled S ℓ i (child m z d)) : Tiled S ℓ (i+1) z

theorem Tiled.cover {S : Pins R} (h : S.Tiled ℓ i z) :
    tile 0 (combine (extent m i) ℓ) z ⊆ S.patch i z := by
  induction h with
  | leaf hz h =>
    rw [patch,dite_eq_left hz,extent]
    intro w hw
    obtain ⟨d,hd⟩ := covers hw
    exact mem_biUnion.mpr ⟨d,mem_univ _,h d hd⟩
  | parent hd _ ih =>
    rw [patch,extent,combine_assoc]
    intro w hw
    obtain ⟨d,hd'⟩ := covers hw
    exact mem_biUnion.mpr ⟨d,mem_univ _,by rw [hd d]; exact ih d hd'⟩

end Pins

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
