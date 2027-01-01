module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Spatial

/-! An arbitrary placement and its reflected placement have the same price.
An isolated short support may straddle the equator. Neither placement has
to be fixed on such a support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 140000
open Spherical.Projection

theorem mirror_card (i : Finset (Cell n)) : (mirror i).card = i.card :=
  card_image_of_injective i (Function.Involutive.injective Cell.mirror_mirror)

theorem mirror_nonempty {i : Finset (Cell n)} (hi : i.Nonempty) : (mirror i).Nonempty :=
  hi.image _

theorem mirror_singleton (x : Cell n) : mirror {x} = {x.mirror} := image_singleton ..

theorem mirror_member {i : Finset (Cell n)} {x : Cell n} (h : x ∈ i) : x.mirror ∈ mirror i :=
  mem_image_of_mem _ h

theorem mirror_parent (hb : 0 < b) (t : Finset (Cell (n*b))) :
    mirror (t.image (Cell.parent hb)) = (mirror t).image (Cell.parent hb) := by
  rw [mirror,mirror,image_image,image_image]
  exact congrArg (fun f => t.image f) (funext fun i => (Orientation.parent_mirror hb i).symm)

def reverseAnchor (a : Anchor n) : Anchor n :=
  fun i hi => ⟨(a (mirror i) (mirror_nonempty hi)).val.mirror,
    (mirror_twice i).subset (mirror_member (a (mirror i) (mirror_nonempty hi)).property)⟩

def anchors (n : ℕ) : Bool → Anchor n :=
  let a : Anchor n := fun _ hi => ⟨hi.choose,hi.choose_spec⟩
  fun e => if e then reverseAnchor a else a

def Paired (a : Bool → Anchor n) : Prop :=
  ∀ e i (hi : i.Nonempty), (a (!e) (mirror i) (mirror_nonempty hi)).val =
    (a e i hi).val.mirror

theorem paired (n : ℕ) : Paired (anchors n) := by
  let a : Anchor n := fun _ hi => ⟨hi.choose,hi.choose_spec⟩
  have h {i j : Finset (Cell n)} (hi : i.Nonempty) (hj : j.Nonempty) (he : i = j) :
      (a i hi).val = (a j hj).val := by subst j; rfl
  intro e i hi
  cases e
  · exact congrArg Cell.mirror (h _ hi (mirror_twice i))
  exact (Cell.mirror_mirror (a (mirror i) (mirror_nonempty hi)).val).symm

theorem target_small (a : Bool → Anchor (n*b)) (hp : Paired a) (e : Bool)
    (hb : 0 < b) {i : Finset (Cell (n*b))} (hi : i.Nonempty) (hs : 8*i.card ≤ b) :
    seat (a (!e)) hb {.inl (mirror i)} = mirror (seat (a e) hb {.inl i}) := by
  rw [seat_small (a e) hb hi hs,seat_small _ _ (mirror_nonempty hi)
    (by rw [mirror_card]; exact hs),hp e i hi,Orientation.parent_mirror,mirror_singleton]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit
end
