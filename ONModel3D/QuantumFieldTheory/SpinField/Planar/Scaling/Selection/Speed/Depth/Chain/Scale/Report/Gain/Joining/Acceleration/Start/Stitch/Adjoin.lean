module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Address
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Quiet

/-! Separate the exterior test from every mark, and also from the root wherever the exterior cuts are inactive. The terminal tensor stays inside the functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset Network Network.Flow Network.Flow.Mark
open Letter.Period.Magnetic.Insertion.Tree (Branch Wall Template)
open Spherical Spherical.Mixed
open Spherical.Mixed.Magnetic (Carries Compatible allowed)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

variable {κ J ι : Type} [CommRing J] {z w u : Atlas.Space}
    {x : Branch (Space J) ι} {a : J} {h t : Space J}
    {L H P : Space J →ₗ[J] J}

open Speed.Depth.Radial.Magnetic.Word
open Network.Flow.Room (markSet)
open Letter.Period.Magnetic.Insertion.Tree.Route (packet hit physical sample mark_injective)
variable [Fintype κ] [Algebra ℝ J] (b : Book κ) (D : Module.End J (κ → J))
    (C : Matrix κ κ J) (L H : Space J →ₗ[J] J) (F : Frame κ)

    (w Y : Atlas.Space) (g : Graph) (f : ℕ → ι)
    (hf : Fit F) (hg : Legal F.protect F.ratio.val (g.place w).2)

local notation "p₀" => Tree.data (g.place w)
local notation "r₀" => Graph.initial g w

open Spherical.Projection.Registration (Model position)
open Spherical.Projection.Registration.Patch (pair Separated)
open Spherical.Projection.Registration.Patch.Cut (left right Packed OpenAt)
variable {w g} {G : Graph} {M : Model F}
local notation "U₀" => Spherical.Projection.Registration.Patch.union g G

open Letter.Period.Magnetic.Insertion.Tree (Reading)
open Network.Flow.Room (mem_markSet pair_mark mark_index)
local notation "f₁" => send id (left g G)
local notation "f₂" => send id (right g G)
local notation "p₁" => Spherical.Projection.Registration.Patch.pair g G
local notation "X₀" => output b D C L H F (U₀) w Y
local notation "X₁" => output b D C L H F g w Y
local notation "X₂" => output b D C L H F G w Y
set_option maxHeartbeats 1000000

variable (R : Letter.Period.Magnetic.Insertion.Tree.Reading (Space J) J)
    (h₀ : Packed M g) (h₁ : Packed M G) (hs : Separated M g G)
    (hw : ‖w‖ = 1) (h₂ : OpenAt M w g) (h₃ : OpenAt M w G)
local notation "A₁" => gather (markSet g.word) (f₁) (X₁)
local notation "A₂" => gather (markSet G.word) (f₂) (X₂)

omit [Algebra ℝ J] in
theorem gather_miss {σ τ E : Type} [CommRing E] {s : Finset σ} {f : σ → τ}
    (V : Letter.Period.Magnetic.Insertion.Tree.Reading E J) (x : Branch E σ)
    {j : τ} (h : ∀ i ∈ s, f i ≠ j) : V.edge (gather s f x) j = 0 := by
  rw [gather_edge]
  refine sum_eq_zero fun i hi => ?_
  exact (h i (mem_filter.mp hi).1 (mem_filter.mp hi).2).elim

include hf h₀ h₁ hs hw h₂ h₃

theorem root_external (h : Miss F G Y) :
    R.root (X₀) = (R.adjoining (G.state w b L D F)).root (X₁) := by
  rw [← gather_root (markSet (Graph.word (U₀))) id R (X₀),
    separated b D C L H F Y id hf h₀ h₁ hs hw h₂ h₃,
    R.root_mul _ (show (A₂).Outside from outside_output b D C L H F w h),
    gather_base,output_base,gather_root]

theorem edge_external {i : ℕ} (hi : i ∈ markSet g.word) :
    R.edge (X₀) (f₁ i) = (R.adjoining (G.state w b L D F)).edge (X₁) i := by
  have hx : Set.InjOn (id : ℕ → ℕ) ↑(markSet (Graph.word (U₀))) := fun _ _ _ _ => id
  have hm := gather_single R (X₀) hx (sends_left (G := G) hi)
  rw [separated b D C L H F Y id hf h₀ h₁ hs hw h₂ h₃,R.edge_mul,id_eq,
    gather_single _ (X₁) (sends_injective (G := G)) hi,
    gather_miss (s := markSet G.word) (f := f₂) (j := f₁ i) _ (X₂)
      (fun _ hj => (sends_apart hi hj).symm),
    add_zero,gather_base,output_base] at hm
  exact hm.symm

theorem edge_external_right {j : ℕ} (hj : j ∈ markSet G.word) :
    R.edge (X₀) (f₂ j) = (R.adjoining (g.state w b L D F)).edge (X₂) j := by
  have hx : Set.InjOn (id : ℕ → ℕ) ↑(markSet (Graph.word (U₀))) := fun _ _ _ _ => id
  have hm := gather_single R (X₀) hx (sends_right (g := g) hj)
  rw [separated b D C L H F Y id hf h₀ h₁ hs hw h₂ h₃,R.edge_mul,id_eq,
    gather_single _ (X₂) (sends_injective_right (g := g)) hj,
    gather_miss (s := markSet g.word) (f := f₁) (j := f₂ j) _ (X₁)
      (fun _ hi => sends_apart hi hj),
    zero_add,gather_base,output_base] at hm
  exact hm.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
