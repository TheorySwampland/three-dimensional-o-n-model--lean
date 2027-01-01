module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Choices
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Open

/-! Select ordinary packets through an entire chain subtree. The
uncut term descends into all children while the split terms stop
with an ordinary inner graph. -/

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

variable {E : Type} [SeminormedAddCommGroup E] (χ : J →+ E)
    (ha : g.Coherent w F)

variable (t : Diagram.Chain (form (kinds (g.place w))) → Sphere)
    (ht : ∀ j, ∀ i < (form (kinds (g.place w))).2.2 j+1,
      Clear b w (g.patch w j) (Book.sphere F.ratio (t j) i))
local notation "Ready" => g.Converted w b L D F t
local notation "chg" => g.choices w F
include hc hg hd h hw hp ha ht

set_option maxHeartbeats 950000 in
theorem dominant (i : Diagram.Branch (σ)) :
    Selects χ (g.branch w b L D F i) ((Ready) i) ((chg) i) := by
  have hA := one_lt_two.trans_le (Book.bound h)
  have hl := hp.legal hc hd h.one F.ratio_ge hw
  generalize hn : (Diagram.Forest.subtree F.protect F.ratio.val (p) univ i).card = n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    cases i with
    | inl i =>
      rw [branch_leg _ _ _ _ _ _ h]
      exact Selects.fixed (.leg i) (g.choices_one w F _)
    | inr j =>
      have h₀ (i) : 0 ≤ (chg) i := zero_le_one.trans (g.choices_one w F i)
      have hh (i) (hi : i ∈ g.below w F j) :
          Selects χ (g.branch w b L D F i) ((Ready) i) ((chg) i) :=
        ih _ ((Diagram.Forest.child_subtree_card_lt hA h.ratio hi).trans_eq hn) i rfl
      have h₁ := Selects.product h₀ hh
      have h₂ : Selects χ (b.packet L D F.ratio (t j)
          (g.input w b L D F j) ((σ).2.2 j+1)) ((Ready) (.inr j))
          (∏ i ∈ g.below w F j, (chg) i) := by
        rw [← packet_apply]
        apply h₁.along
        rintro _ ⟨f,hf,rfl⟩
        rw [packet_apply]
        exact .whole j f hf
      rw [branches h hl]
      refine h₂.paired (u := fun i => g.openAt w b L D F t j i true)
        (v := fun i => g.openAt w b L D F t j i false)
        (one_le_prod₀ fun i _ => g.choices_one w F i) ?_
        (fun i hi => .split j i hi true) (fun i hi => .split j i hi false)
      exact open_eq b L D hc hg hd h hw hp t j (ha j) (ht j)

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
