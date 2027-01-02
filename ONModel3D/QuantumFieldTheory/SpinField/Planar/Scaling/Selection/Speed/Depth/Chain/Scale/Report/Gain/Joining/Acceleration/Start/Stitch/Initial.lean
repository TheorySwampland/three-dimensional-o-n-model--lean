module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Adjoin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Far

/-! Read a native chart inside a mixed spherical state. The full remote tensor is evaluated only when the chosen reading is taken. -/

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

open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch (Separated)
open Spherical.Projection.Registration.Patch.Cut (left Packed OpenAt)
variable {G : Graph} {M : Model F}
    (hf : Fit F) (h : Packed M (Graph.single z hz O)) (h' : Packed M G)
    (hs : Separated M (Graph.single z hz O) G) (ho : OpenAt M z G)
local notation "U₀" => Spherical.Projection.Registration.Patch.union (g₀) G
local notation "f₁" => send id (left (g₀) G)
local notation "X₀" => output b D C L H F (U₀) z (Atlas.chart z y)
local notation "X₁" => output b D C L H F (g₀) z (Atlas.chart z y)
local notation "Y₀" => Letter.Period.Magnetic.Insertion.Tree.Route.sample b L H D C y F O
local notation "V₀" => Template.read L H
local notation "E₀" => Letter.Period.Magnetic.Insertion.Tree.Reading.adjoining (Template.read L H) (Graph.state G z b L D F)

set_option maxHeartbeats 1100000

include h

omit [Fintype κ] in
theorem native_open : OpenAt M z (g₀) := by
  intro i
  refine le_trans ?_ (h.internal i)
  exact mul_le_mul_of_nonneg_right (div_le_self (zero_le_one.trans M.guard_pos)
    (by norm_num : (1:ℝ) ≤ 2)) (Graph.final_pos (g := g₀) F.ratio_ge i).le

include hf

omit [Fintype κ] in
theorem native_legal : Legal F.protect F.ratio.val O.2 := by
  have hl := Spherical.Projection.Registration.Patch.Cut.legal
    hf h hz (native_open F hz O h)
  rw [Graph.single_place] at hl
  exact hl

include h' hs ho

theorem native_root (hm : Miss F G (Atlas.chart z y)) :
    (V₀).root (X₀) = (E₀).root (Y₀) := by
  rw [root_external b D C L H F (Atlas.chart z y) hf (V₀)
    h h' hs hz (native_open F hz O h) ho hm,
    ← gather_root (markSet O) (R₀) (E₀) (X₁),
    single b D C L H F hz O y hf (native_legal F hz O hf h)]

theorem far_root (hm : ∀ i, (G.word.2 i).marks ≠ 0 →
      2*G.finalScale F.ratio.val i ≤ dist (Atlas.chart z y) (G.point i)) :
    (V₀).root (X₀) = (E₀).root (Y₀) :=
  native_root b D C L H F hz O y hf h h' hs ho
    (misses F (Atlas.chart z y) hf h' (Atlas.chart_norm z y) hm)

theorem native_edge {i : ℕ} (hi : i ∈ markSet O) :
    (V₀).edge (X₀) (f₁ i) = (E₀).edge (Y₀) (R₀ i) := by
  have hl := native_legal F hz O hf h
  have he := gather_single (E₀) (X₁) (mark_injective (Room.of_fit hf) hl) hi
  rw [single b D C L H F hz O y hf hl] at he
  exact (edge_external b D C L H F (Atlas.chart z y) hf (V₀) h h' hs hz
    (native_open F hz O h) ho hi).trans he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
