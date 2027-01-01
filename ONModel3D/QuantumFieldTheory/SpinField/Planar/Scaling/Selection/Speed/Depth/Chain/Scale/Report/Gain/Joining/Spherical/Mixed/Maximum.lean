module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Dominant

/-! Select a single ordinary terminal forest for every additive
measurement of the actual mixed scalar, including an individual
Taylor coefficient. -/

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

set_option maxHeartbeats 800000 in
theorem maximum :
    ∃ y : Diagram.Branch (σ) → Space J, (∀ i ∈ g.rootsAt w F, (Ready) i (y i)) ∧
      ‖χ (g.value w b L D F)‖ ≤ (∏ i, (1+2*((g.word.2 i).marks:ℝ))) *
        ‖χ (L (∏ i ∈ g.rootsAt w F, y i))‖ := by
  have h₀ (i) : 0 ≤ (chg) i := zero_le_one.trans (g.choices_one w F i)
  have hs := Selects.product (s := g.rootsAt w F) h₀
    (fun i _ => dominant b L D hc hg hd h hw hp χ ha t ht i)
  obtain ⟨_,⟨y,hy,rfl⟩,h₁⟩ := hs L
  refine ⟨y,hy,?_⟩
  rw [value,original,← forest h (hp.legal hc hd h.one F.ratio_ge hw)]
  exact h₁

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
