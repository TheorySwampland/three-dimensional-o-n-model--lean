module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Origin

/-! The single-letter variables beneath a retained cell form its full
integer block, with no auxiliary variables from outside the block. -/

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

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Block (center width)
open Frontier.Letter.Physical (daughter_level)

abbrev Pixel (L : Experiment.Layout m) := ↥L.leaf × ↥(box m)

def pixels (L : Experiment.Layout m) (S : Finset L.Index) :=
  (univ.filter fun p : Pixel L => Sum.inl p ∈ S).image fun p => L.slot (.inl p)

theorem pixel_iff {y : Site} :
    y ∈ pixels L S ↔ ∃ p : Pixel L, Sum.inl p ∈ S ∧ L.slot (.inl p) = y := by
  simp only [pixels,mem_image,mem_filter,mem_univ,true_and]

def Band (L : Experiment.Layout m) (j : ℕ) := ∀ i < j, ∀ z, L.Regular i z

theorem lower_band (L : Experiment.Layout m) (k : ℕ) :
    Band (L.grow (k+1)) (k+2) := fun _ hi => L.regular_below (Nat.le_of_lt_succ hi)

theorem branch_pixels (h : Band L n) (hx : L.level x ≤ n)
    {y : L.Index} (hy : y ∈ Frontier.Letter.Physical.below L x) (ℓ : ℕ) :
    L.pixels ℓ y ⊆ L.pixels ℓ x := by
  have hd : Descends L x y := (mem_filter.mp hy).2
  clear hy
  induction hd with
  | first => exact Subset.rfl
  | @step z d hz ih =>
    have ht : z.val.1+1 ≤ L.level x := hz.bound
    exact (L.daughter_pixels ℓ z (h _ (by omega) _) d).trans ih

theorem pin_iff {p : Pixel L} {y : Site} : y ∈ L.pixels 0 (.inl p) ↔ L.slot (.inl p) = y := by
  change y ∈ tile 0 0 (L.slot (.inl p)) ↔ _
  unfold tile
  rw [mem_move_box]
  simp [Stress.Fixed.Construction.Mesh.Root.Block.center,Stress.Fixed.Construction.Mesh.Root.Block.width,eq_comm]

theorem locate_pin (h : Band L n) (hx : L.level x ≤ n) {y : Site}
    (hy : y ∈ L.pixels 0 x) : y ∈ pixels L (Frontier.Letter.Physical.below L x) := by
  refine pixel_iff.mpr ?_
  induction x using WellFounded.induction (measure L.level).wf with
  | h x ih =>
    cases x with
    | inl p => exact ⟨p,below_self ..,pin_iff.mp hy⟩
    | inr z =>
      have hh : z.val.1+1 ≤ n := hx
      rw [L.partition _ z (h _ hh _)] at hy
      obtain ⟨d,_,hd⟩ := mem_biUnion.mp hy
      have hl := daughter_level z d
      obtain ⟨p,hp,he⟩ := ih _ (show L.level (daughter L z d) < L.level (.inr z) by omega)
        (by omega) hd
      exact ⟨p,mem_below.mpr ((Layer.Below.daughter z d).trans (mem_below.mp hp)),he⟩

theorem block_eq (h : Band L n) (hx : L.level x ≤ n) :
    pixels L (Frontier.Letter.Physical.below L x) = L.pixels 0 x := by
  refine Subset.antisymm ?_ (fun _ => locate_pin h hx)
  intro y hy
  obtain ⟨p,hp,rfl⟩ := pixel_iff.mp hy
  exact branch_pixels h hx hp 0 (pin_iff.mpr rfl)

theorem shadow_pixels (h : Band L (k+2)) (hz : ∀ y ∈ Z, (k+1,y) ∈ L.nodes) (z : ↥Z) :
    pixels L ((shadows hz).sites z) = tile 0 (Experiment.Layout.radius m 0 (k+2)) z.val :=
  block_eq h (x := Frontier.Letter.Physical.root hz z) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
