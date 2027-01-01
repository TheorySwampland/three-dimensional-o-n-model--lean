module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Round
import Mathlib.Tactic.Linarith

/-! Every interior branch can be read back in the enclosing
chain's native coordinates without truncation. The proof uses a
single physical comparison for each descendant. -/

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

local notation "insideAt" => Diagram.BranchInside F.protect F.ratio.val (p)
local notation "areaAt" => Diagram.Forest.subtree F.protect F.ratio.val (p) univ

include hc hg hd h hw in
omit [Fintype κ] in
theorem allows {j : Diagram.Chain (σ)} (i : Diagram.Branch (σ)) (hi : insideAt i (.inr j)) :
    g.Allows F.ratio.val (g.index w i) (g.patch w j) := by
  have ht := (Tree.item_within _ _).mpr hi
  rw [placed,placed] at ht
  exact under hc hd h.protect F.ratio_ge hw ht hg

set_option maxHeartbeats 800000 in
include hc hg hd h hw in
theorem reverse {j : Diagram.Chain (σ)} (i : Diagram.Branch (σ)) (hi : insideAt i (.inr j)) :
    returns w (g.patch w j) (g.branch w b L D F i) := by
  have ha := one_lt_two.trans_le (Book.bound h)
  have hr : 32 ≤ d := by linarith only [hd,h.protect]
  generalize hn : (areaAt i).card = n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    have he := allows hc hg hd h hw i hi
    have hp := hc.allows hg hr F.ratio_ge (g.index w i)
    have hu := g.unit (g.index w i)
    have hz : ‖g.patch w j‖ = 1 := g.unit _
    cases i with
    | inl i =>
      rw [branch_leg _ _ _ _ _ _ h]
      let a := (p).1 i
      have he' : (g.place w).2 (g.index w (.inl i)) = .inl a := (g.placed w _).symm
      have hu' : (g.word.2 (g.index w (.inl i))).center ∈
          Atlas.openDomain (g.pole (g.index w (.inl i))) (g.patch w j) :=
        he _ (by rw [sub_self,Mobius.Table.radius_zero]; exact
          mul_nonneg (by norm_num) (Item.last_pos F.ratio_ge _).le)
      have hp' : (g.word.2 (g.index w (.inl i))).center ∈
          Atlas.openDomain (g.pole (g.index w (.inl i))) w :=
        hp _ (by rw [sub_self,Mobius.Table.radius_zero]; exact
          mul_nonneg (by norm_num) (Item.last_pos F.ratio_ge _).le)
      have hq : a.1 ∈ Atlas.openDomain w (g.patch w j) := by
        have ht := congrArg Item.center he'
        change (item _ _ _).center = a.1 at ht
        rw [center] at ht
        rw [← ht]
        change Atlas.chart w _ ≠ _
        rw [Atlas.chart_change hu hw hp']
        exact hu'
      unfold returns
      rw [lift_token,lift_token,inverse_leg hw hz hq]
    | inr i =>
      have hu' := g.native w (.inr i)
      unfold Allows at he hp
      rw [← hu'] at he hp
      rw [branch_chain _ _ _ _ _ _ h]
      refine return_chain b L D F.ratio _ hu hw hz F.ratio_ge (n := (σ).2.2 i)
        hp he (returns_prod _ _ ?_) _ le_rfl
      intro t ht
      exact ih _ ((Diagram.Forest.child_subtree_card_lt ha h.ratio ht).trans_eq hn)
        t ((Diagram.Forest.child_inside ht).trans ha h.ratio hi) rfl

include hc hg hd h hw in
theorem reverse_input (j : Diagram.Chain (σ)) :
    returns w (g.patch w j) (g.input w b L D F j) :=
  returns_prod (g.below w F j) (g.branch w b L D F) (fun i hi =>
    reverse b L D hc hg hd h hw (j := j) i (Diagram.Forest.child_inside hi))

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
