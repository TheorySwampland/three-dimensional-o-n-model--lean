module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Native
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Root

/-! The native numeric label reads the correct single mark of the physical route. The root and the full derivative also agree. -/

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
    (hz : ‖z‖ = 1) (O : Family) (y : Point 2)

local notation "g₀" => Graph.single z hz O
local notation "idx" => Diagram.Chain (form (kinds O))
local notation "P₀" => Letter.Period.Magnetic.Insertion.Tree.Route.physical b L H D C
local notation "R₀" => markSphere F.ratio O
local notation "H₀" => side F (g₀) (Atlas.chart z y)

local notation "X₀" => output b D C L H F (g₀) z (Atlas.chart z y)
local notation "Y₀" => Letter.Period.Magnetic.Insertion.Tree.Route.sample b L H D C y F O
local notation "V₀" => Template.read L H
variable (hf : Fit F) (ho : Legal F.protect F.ratio.val O.2)
omit [Algebra ℝ J] in
theorem gather_single {σ τ E : Type} [CommRing E] {s : Finset σ} {f : σ → τ}
    (R : Letter.Period.Magnetic.Insertion.Tree.Reading E J) (x : Branch E σ)
    (h : Set.InjOn f ↑s) {i : σ} (hi : i ∈ s) :
    R.edge (gather s f x) (f i) = R.edge x i := by
  refine (gather_edge s f R x (f i)).trans (sum_eq_single_of_mem i
    (mem_filter.mpr ⟨hi,rfl⟩) ?_)
  intro j hj hn
  obtain ⟨hj,hg⟩ := mem_filter.mp hj
  exact (hn (h hj hi hg)).elim

include hf ho

theorem root_native :
    (V₀).root (X₀) =
      Letter.Period.Magnetic.Insertion.Chain.root b L H D y C (F := F) O := by
  have he := gather_root (markSet O) (R₀) (V₀) (X₀)
  rw [single b D C L H F hz O y hf ho] at he
  exact he.symm

theorem total_native : (V₀).total (X₀) = (V₀).total (Y₀) := by
  have he := gather_total (markSet O) (R₀) (V₀) (X₀)
  rw [single b D C L H F hz O y hf ho] at he
  exact he.symm

theorem edge_native {i : ℕ} (hi : i ∈ markSet O) :
    (V₀).edge (X₀) i = (V₀).edge (Y₀) (R₀ i) := by
  have he := gather_single (V₀) (X₀) (mark_injective (Room.of_fit hf) ho) hi
  rw [single b D C L H F hz O y hf ho] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
