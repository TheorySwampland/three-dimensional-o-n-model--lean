module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Ancestry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.PixelTest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Inside

/-! Both the shallow chart and every deeper restart use the central Euclidean sensor on the raw letters which survive activation. -/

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

open Translation.Placement (ancestor ancestor_child finer Decoder Index Outer)
open Frontier.Letter.Physical (mother_unique)
open Frontier.Letter.Physical.TreeLaw (first live_iff)
open Frontier.Letter.Physical.Stationary (Interior)
open Reference Critical
open QFTInfra.Foundation (Point)

theorem pin_parent (hl : L.Separate) {i : ↥L.nodes} {p : Pixel L}
    (h : Sum.inl p ∈ Frontier.Letter.Physical.below L (.inr i)) :
    Sum.inr (Frontier.Letter.Physical.TreeLaw.first L p.1) ∈ Frontier.Letter.Physical.below L (.inr i) := by
  have hh : Descends L (.inr i) (.inl p) := (mem_filter.mp h).2
  generalize he : Sum.inl p = y at hh
  cases hh with
  | first => contradiction
  | @step z d hd =>
    have hm : Frontier.Letter.Physical.TreeLaw.first L p.1 = z := mother_unique (a := Frontier.Letter.Physical.TreeLaw.first L p.1) (d := p.2) hl he
    exact mem_filter.mpr ⟨mem_univ _,hm.symm ▸ hd⟩

theorem central_upper (hl : L.Separate) (hn : ∀ x ∈ A, ∃ y, x = Sum.inr y)
    (ht : Frontier.Letter.Physical.Stationary.Interior A N) {J : Finset ↥A} (h : z ∈ raw A J) :
    ancestor m 1 z ∈ box N := by
  obtain ⟨i,_,hi⟩ := raw_iff.mp h
  obtain ⟨p,hp,rfl⟩ := pixel_iff.mp hi
  change ancestor m 1 (child m p.1.val p.2) ∈ box N
  rw [ancestor_child,ancestor]
  obtain ⟨j,hj⟩ := hn _ i.property
  rw [hj] at hp
  exact ht p.1 ((live_iff _ _).mpr ⟨_,hj ▸ i.property,pin_parent hl hp⟩)

variable {B C : Type} [Fintype B] [Fintype C] {O : Set (Point 2)}
    {μ : FieldLaw 2} {R : Reader C} {Δ : ℝ} {p : Decoder Index B}
    {d : Outer μ R i N Z} {V : Finset Site}

theorem watches_pixels (ht : ∀ z ∈ V, ancestor m n z ∈ box N)
    (ho : ∀ z ∈ V, pixelCell m n z ⊆ O) :
    Watches (finer Δ m n d p) V O :=
  fun z hz b => pixel_read (ht z hz) (ho z hz) b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
