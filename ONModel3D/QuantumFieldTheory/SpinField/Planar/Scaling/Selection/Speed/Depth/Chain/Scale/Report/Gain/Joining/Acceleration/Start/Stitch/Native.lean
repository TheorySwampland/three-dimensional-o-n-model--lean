module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Forest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Regroup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Number

/-! When all poles agree, every mixed wall and its natural seam index reproduce the literal physical route of the original family. -/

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

omit [Fintype κ] in
theorem screen_native (q : Sphere) :
    screen b D L H C z z q = P₀ q := by
  simp only [screen,Letter.Period.Magnetic.Insertion.Tree.Route.physical,Mixed.Terminal.diagonal]

omit [Fintype κ] in
theorem number_native (i : idx) (j : ℕ) :
    R₀ (number (g₀) i j) = Book.sphere F.ratio ((Tree.data O).2 i) j := by
  let x := pick (chained (kinds O)) i
  change markSphere F.ratio O (Nat.pair x.val j) = _
  rw [markSphere,Room.slot_eq,Nat.unpair_pair]
  change (O.2 x).sphere F.ratio j = Book.sphere F.ratio (O.2 x).seat j
  cases O.2 x <;> rfl

omit [Fintype κ] in
theorem side_native (i : idx) (j : ℕ) :
    H₀ i j = hit y (Book.sphere F.ratio ((Tree.data O).2 i) j) := by
  change (if Atlas.chart z y = -z then false else
    hit (Atlas.coord z (Atlas.chart z y)) (Book.sphere F.ratio ((Tree.data O).2 i) j)) = _
  rw [ite_eq_right (Atlas.chart_ne hz y),Atlas.coord_chart]

theorem segment_native (i : idx) (x : Branch (Space J) Sphere) (n : ℕ) :
    segment b D C L H z z ((Tree.data O).2 i) F.ratio (H₀ i)
      (R₀ ∘ number (g₀) i) x n =
      Letter.Period.Magnetic.Insertion.Tree.Route.packet (P₀) F.ratio y ((Tree.data O).2 i) x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [segment,Letter.Period.Magnetic.Insertion.Tree.Route.packet,Function.comp_apply,number_native,side_native,screen_native,ih]

theorem single (hf : Fit F) (ho : Legal F.protect F.ratio.val O.2) :
    gather (markSet O) R₀ (output b D C L H F (g₀) z (Atlas.chart z y)) =
      Letter.Period.Magnetic.Insertion.Tree.Route.sample b L H D C y F O := by
  erw [gather_output b D C L H F z (g₀) (Atlas.chart z y) R₀]
  have hp : ((g₀).place z).2 = O.2 := by
    funext i
    exact item_self _ _
  rw [hp]
  let T := Letter.Period.Magnetic.Insertion.Tree.Route.rule (P₀) (token J) F.ratio y
  have he : Tree.Evaluates F.protect F.ratio.val T (Tree.nodes O)
      (Letter.Period.Magnetic.Insertion.Tree.Route.sample b L H D C y F O) :=
    Letter.Period.Magnetic.Insertion.Tree.evaluates T hf.one F.ratio_ge
  refine Tree.Evaluates.unique ?_ he hf.one F.ratio_ge
  rw [← Tree.items_draw]
  refine evaluates b D C L H F (Tree.data O) (Tree.data O) (chartOf (g₀)) z (H₀)
    (fun i => R₀ ∘ number (g₀) i) hf (Tree.item_injective hf.one F.ratio_ge ho) T ?_ ?_
  · intro i
    exact mul_one _
  exact fun i x => (segment_native b D C L H F hz O y i x _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
