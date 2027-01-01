module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Reverse
import Mathlib.Tactic.Linarith

/-! Replace any chosen chain in the actual graph, in an arbitrary
linear exterior context. All its children remain together and no
assumption about fitted coefficient arrays is needed. -/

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

def sourceAt (j : Diagram.Chain (σ)) : Space J :=
  lift J w (g.patch w j) (g.input w b L D F j)

def outwardAt (j : Diagram.Chain (σ)) (O : Space J →ₗ[J] J) :=
  O (b.packet L D F.ratio ((p).2 j) (g.input w b L D F j) ((σ).2.2 j+1))

def splitAt (j : Diagram.Chain (σ)) (O : Space J →ₗ[J] J) (i : ℕ) :=
  let z := g.patch w j
  let q := (g.initial w).2 j
  let s := Book.sphere F.ratio (move z w q) i
  let r := Book.sphere F.ratio q i
  let M := joinAt b L D F.ratio q (z := z) (w := w) O ((σ).2.2 j+1) i
    (g.sourceAt w b L D F j)
  M (b.front J s) (lift J w z ∘ b.rear J s) -
    M (lift J z w ∘ b.front J r) (b.rear J r)

theorem destination (j : Diagram.Chain (σ)) :
    (p).2 j = move (g.patch w j) w ((g.initial w).2 j) := by
  let i := g.index w (.inr j)
  change ((g.place w).2 i).seat = move (g.pole i) w (g.word.2 i).seat
  change (item _ _ _).seat = _
  cases g.word.2 i <;> rfl

variable {g w F} {d : ℝ}

set_option maxHeartbeats 600000 in
theorem expand (hc : g.Clearance (d/2) F.ratio.val w) (hg : g.Internal d F.ratio.val)
    (hd : 16*F.protect ≤ d) (h : Fit F) (hw : ‖w‖ = 1)
    (j : Diagram.Chain (σ)) (O : Space J →ₗ[J] J) :
    O (g.branch w b L D F (.inr j)) =
      g.outwardAt w b L D F j O +
        ∑ i ∈ range ((σ).2.2 j+1), g.splitAt w b L D F j O i := by
  let t := g.index w (.inr j)
  have hh := g.native w (.inr j)
  have hx := occurrence b L D F.ratio ((g.initial w).2 j) g w hw F.ratio_ge t
    ((σ).2.2 j) hh.symm
    (hc.return_domain hg (by linarith only [hd,h.protect]) F.ratio_ge hw t)
    (g.sourceAt w b L D F j) O
  have he : lift J (g.pole t) w (g.sourceAt w b L D F j) = g.input w b L D F j :=
    reverse_input b L D hc hg hd h hw j
  dsimp only at hx
  rw [he] at hx
  rw [branch_chain _ _ _ _ _ _ h,outwardAt,destination]
  exact hx

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
