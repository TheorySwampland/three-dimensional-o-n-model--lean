module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Read

/-! Read a moving physical table at a chosen insertion point.
Every actual sphere has its own inverse and its own variation.
The selected reading and the edge readings share a single branch
state before the derivative is summed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion

open Finset Network
open Network.Flow (Frame Sphere Hulled)
open Network.Flow.Mark (Space Book token)
open Letter.Period.Magnetic.Insertion.Tree (Template)
open Letter.Period.Magnetic.Insertion.Tree.Route (value)
open QFTInfra.Foundation (Point)
open WordJet (Direction)
open PowerSeries (C)
open Reconcile
open scoped Classical

variable {κ : Type} [Fintype κ] (b : Book κ)
    (L H : Space Direction →ₗ[Direction] Direction)
    (G E : Sphere → Matrix κ κ Direction)

def template (q : Sphere) : Template (Space Direction) Direction κ where
  front := b.front Direction q
  rear j := L.comp (LinearMap.mul Direction _ (b.rear Direction q j))
  moved j := H.comp (LinearMap.mul Direction _ (b.rear Direction q j))
  dual i j := G q i j
  correction i j := E q i j

variable [DecidableEq κ] (F : Frame κ) (y : Point 2)

def change (g : Sphere) :=
  Dynamic.dual b L g * Dynamic.pairing b H g * Dynamic.dual b L g

def sample (w : Flow.Family) :=
  value (template b L H (Dynamic.dual b L) (change b L H)) (token Direction)
    F.protect F.ratio y w

def root (v : Flow.Family) := (Template.read L H).root (sample b L H F y v)

def edge (v : Flow.Family) (q : Sphere) := (Template.read L H).edge (sample b L H F y v) q

def adjoin (X : Space Direction) : Space Direction →ₗ[Direction] Direction :=
  L.comp (LinearMap.mul Direction _ X)

theorem adjoin_apply (X W : Space Direction) : adjoin L X W = L (W * X) :=
  congrArg L (mul_comm X W)

def point (Y : Sphere → Space Direction) (p : Hulled) :=
  root b L (adjoin L (Y p.2)) F p.2.1 p.1

def color (u : κ → ℝ) (l : ℕ) (q : Sphere) :=
  ∑ c, C (u c) • Limb.current b F L q l c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion
end
