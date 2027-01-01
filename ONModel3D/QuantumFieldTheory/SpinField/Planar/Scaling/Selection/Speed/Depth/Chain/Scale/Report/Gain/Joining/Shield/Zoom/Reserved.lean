module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Domain
import Mathlib.Tactic.Linarith

/-! Deleted prices lie within the initial common neighborhood. Each
removed parent is already counted among the integral ancestors. -/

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

open Shield.Lattice (point size size_pos size_strict)
open Frontier.Letter.Physical.Ancestor (names)

variable {hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes} {u : ↥Z}

theorem parent_near (hb : Band L (k+2)) (hx : x ∈ (shadows hz).sites u) :
    dist (point L ℓ N (Frontier.Letter.Physical.root hz u)) (point L ℓ N x) < size m ℓ N (k+2)/2 := by
  have hu := branch_pixels hb (x := Frontier.Letter.Physical.root hz u) le_rfl hx ℓ (Shield.Lattice.position_mem L ℓ x)
  have hh := Shield.Lattice.pixel_near (N := N) hu
  rw [Shield.Lattice.loc,Shield.Lattice.point_eq] at hh
  exact hh

theorem reserved (hm : 0 < m) (hb : Band L (k+2)) (hl : k+2 ≤ l)
    (hc : Cluster L ℓ N A l) (hu : u ∈ touching hz A) (hx : x ∈ A) :
    dist (point L ℓ N (Frontier.Letter.Physical.root hz u)) (point L ℓ N x) ≤ 2*size m ℓ N l := by
  obtain ⟨y,hy,hy'⟩ := (touch_iff _ _ _).mp hu
  linarith only [parent_near (ℓ := ℓ) (N := N) hb hy',hc.diameter y hy x hx,
    (size_strict (ℓ := ℓ) (N := N) hm).monotone hl,size_pos m ℓ N l,
    dist_triangle (point L ℓ N (Frontier.Letter.Physical.root hz u)) (point L ℓ N y) (point L ℓ N x)]

theorem recorded (hb : Band L (k+2)) (hl : k+2 ≤ l) (hu : u ∈ touching hz A) :
    (k+2,u.val) ∈ names L ℓ l A := by
  obtain ⟨y,hy,hy'⟩ := (touch_iff _ _ _).mp hu
  have hd : Descends L (Frontier.Letter.Physical.root hz u) y := (mem_filter.mp hy').2
  have he := branch_pixels hb (x := Frontier.Letter.Physical.root hz u) le_rfl hy' ℓ (Shield.Lattice.position_mem L ℓ y)
  exact mem_biUnion.mpr ⟨y,hy,mem_image.mpr
    ⟨k+2,mem_Icc.mpr ⟨hd.bound,hl⟩,Prod.ext rfl (mem_tile.mp he)⟩⟩

theorem paid_prices (hb : Band L (k+2)) (hl : k+2 ≤ l) (A : Finset L.Index) :
    (touching hz A).card ≤ (names L ℓ l A).card := by
  let f := fun z : ↥Z => (k+2,z.val)
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (congrArg Prod.snd he)
  rw [← card_image_of_injective _ hi]
  exact card_le_card (image_subset_iff.mpr fun _ hu => recorded hb hl hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
