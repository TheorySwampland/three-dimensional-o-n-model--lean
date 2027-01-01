module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Print
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Expand
import Mathlib.Tactic.Linarith

/-! An aligned interior satisfies the ordinary packet recursion in
the native chart. Only chain nodes need alignment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word Network

namespace Graph

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (g : Graph) (w : Atlas.Space) (b : Book κ) (L : Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (F : Frame κ)
local notation "σ" => form (kinds (g.place w))
local notation "p" => Tree.data (g.place w)

variable {g w F} {d : ℝ}
    (hc : g.Clearance (d/2) F.ratio.val w) (hg : g.Internal d F.ratio.val)
    (hd : 16*F.protect ≤ d) (h : Fit F) (hw : ‖w‖ = 1)
    (hp : g.Protected d F.ratio.val)
local notation "underAt" => Diagram.BranchInside F.protect F.ratio.val (p)

include hc hg hd h hw

set_option maxHeartbeats 900000 in
theorem step (j : Diagram.Chain (σ)) (ha : g.Aligned w F j)
    (i : Diagram.Branch (σ)) (hi : underAt i (.inr j)) :
    lift J w (g.patch w j) (g.branch w b L D F i) =
      b.rule (induced L (g.patch w j) w) D F.ratio (token J) (g.printed w j i)
        (Tree.merge F.protect F.ratio.val (p)
          (lift J w (g.patch w j) ∘ g.branch w b L D F) (some i)) := by
  cases i with
  | inl i =>
    rw [branch_leg _ _ _ _ _ _ h,lift_token,printed_leg hc hg hd h hw,
      Tree.merge,Diagram.Forest.no_child_leg (one_lt_two.trans_le (Book.bound h)) h.ratio,
      prod_empty,Book.rule,mul_one]
  | inr i =>
    have he := ha i hi
    have hu := hc.allows hg (by linarith only [hd,h.protect]) F.ratio_ge (g.index w (.inr i))
    unfold Allows at hu
    rw [← g.native w (.inr i)] at hu
    rw [branch_chain _ _ _ _ _ _ h,printed_chain _ _ he,← he,
      fetched b L D F.ratio ((g.initial w).2 i) (show ‖g.patch w i‖ = 1 from g.unit _) hw F.ratio_ge
        (n := (σ).2.2 i) hu (reverse_input b L D hc hg hd h hw i),input,map_prod]
    rfl

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
