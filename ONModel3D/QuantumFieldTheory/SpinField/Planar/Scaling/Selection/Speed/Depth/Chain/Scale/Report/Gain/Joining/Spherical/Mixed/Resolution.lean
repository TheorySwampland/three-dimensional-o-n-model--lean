module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Sum

/-! A converted branch keeps the whole standard packet or splits
at one original mark. The two possible projectors have different
front and rear coordinates. All retained inner states are ordinary
states of their original legal interiors. -/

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

variable (t : Diagram.Chain (form (kinds (g.place w))) → Sphere)

def openAt (j : Diagram.Chain (σ)) (i : ℕ) (a : Bool) :=
  let z := g.patch w j
  let q := (g.initial w).2 j
  let u := Book.sphere F.ratio (t j) i
  let r := Book.sphere F.ratio q i
  let inner := b.state (induced L z w) D F ((g.subgraph w F j).place z)
  let y := b.packet (induced L z w) D F.ratio q inner i
  let f := if a then b.front J u else lift J z w ∘ b.front J r
  let e := if a then lift J w z ∘ b.rear J u else b.rear J r
  tail b L D F.ratio (t j) ((σ).2.2 j+1) i
    (strips (induced L z w) D f e y)

inductive Converted : Diagram.Branch (σ) → Space J → Prop
  | leg (i : Diagram.Leg (σ)) : Converted (.inl i) (token J ((p).1 i))
  | whole (j : Diagram.Chain (σ)) (y : Diagram.Branch (σ) → Space J)
      (h : ∀ i ∈ g.below w F j, Converted i (y i)) :
      Converted (.inr j) (b.packet L D F.ratio (t j)
        (∏ i ∈ g.below w F j, y i) ((σ).2.2 j+1))
  | split (j : Diagram.Chain (σ)) (i : ℕ) (hi : i < (σ).2.2 j+1) (a : Bool) :
      Converted (.inr j) (g.openAt w b L D F t j i a)

def Coherent (g : Graph) (w : Atlas.Space) (F : Frame κ) :=
  ∀ j, g.Aligned w F j

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
