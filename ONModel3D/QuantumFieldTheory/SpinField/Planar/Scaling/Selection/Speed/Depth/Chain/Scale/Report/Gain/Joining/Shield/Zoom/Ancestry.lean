module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Unseen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Addresses

/-! Use the true lattice address of every unactivated pixel. All its ancestors at the price level are deleted central cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Frontier.Letter.Physical (Descends daughter below below_closed below_self mem_below
  earlier root shadows indexDecidable stopDecidable)
open Frontier.Letter.Physical.Window (touching touch_iff)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile)
open Recovery.Layer.Band.Tree (child offset)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m n i k ℓ N l : ℕ} {L : Experiment.Layout m} {Z : Finset Site}
    {A S : Finset L.Index} {x : L.Index} {z : Site}

open Translation.Placement (ancestor)
open Stress.Fixed.Construction.Mesh.Root.Block (center width mem_ball)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Recovery.Layer.Band.Tree (tile_combine)

theorem ancestor_eq (m n : ℕ) (z : Site) :
    ancestor m n z = index 0 (Experiment.Layout.radius m 0 n) z := by
  induction n with
  | zero =>
    symm
    apply mem_tile.mp
    rw [Experiment.Layout.radius,tile,mem_move_box]
    simp [ancestor,Stress.Fixed.Construction.Mesh.Root.Block.center,Stress.Fixed.Construction.Mesh.Root.Block.width]
  | succ n ih =>
    rw [Experiment.Reading.ancestor_add,ih]
    symm
    apply mem_tile.mp
    rw [Experiment.Layout.radius,tile_combine,mem_ball]
    have ht := Stress.Fixed.Construction.Mesh.Root.Block.index_mem 0 m
      (index 0 (Experiment.Layout.radius m 0 n) z)
    rw [tile,Stress.Fixed.Construction.Mesh.Root.Block.center,zero_add] at ht
    exact ht

theorem site_ancestor (hb : Band L (k+2)) (hz : ∀ y ∈ Z, (k+1,y) ∈ L.nodes)
    {D : Finset ↥Z} (h : z ∈ sites L hz D) :
    ∃ y ∈ D, ancestor m (k+2) z = y.val := by
  obtain ⟨y,hy,hh⟩ := mem_biUnion.mp h
  rw [shadow_pixels hb hz] at hh
  exact ⟨y,hy,(ancestor_eq _ _ _).trans (mem_tile.mp hh)⟩

theorem central_raw (L : Experiment.Layout m) (hl : L.Separate)
    (hz : ∀ y ∈ L.leaf, (k+1,y) ∈ (L.grow (k+1)).nodes)
    {A : Finset (L.grow (k+1)).Index} (ha : A ⊆ earlier (L.grow (k+1)) k)
    (hn : ∀ x ∈ A, ∃ y, x = Sum.inr y) (ht : ∀ y ∈ touching hz A, y.val ∈ box N)
    {J : Finset ↥A} (h : z ∈ raw A J) :
    ancestor m (k+2) z ∈ box N := by
  obtain ⟨y,hy,he⟩ := site_ancestor (lower_band L k) hz (raw_sites L hl hz ha hn J h)
  exact he.symm ▸ ht y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
