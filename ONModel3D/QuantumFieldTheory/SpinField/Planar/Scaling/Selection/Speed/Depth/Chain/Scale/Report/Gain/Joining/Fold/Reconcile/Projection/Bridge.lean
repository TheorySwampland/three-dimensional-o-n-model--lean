module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Right
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The full action on a bridge matrix is the action on its measured
families. A single finite constant pays for both endpoint weights at
every length, including length zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Finset Network Network.Flow
open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Letter.Packet.Field.Annulus.Symmetry (factor)
open Mark.Group (pattern)
open Mark.Orbit (polarity)
open Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
open scoped Classical Matrix

variable {κ : Type} {F : Frame κ}
open Eliminate (Label low averaged turnList turnList_averaged)
open Finsupp (linearCombination)
open scoped RealInnerProductSpace

variable [Fintype κ] {Q : FieldLaw 2} {Δ p : ℝ}
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))
    {b : Mark.Book κ} {c : κ → Label b.lo b.hi →₀ ℝ}
    {d : κ → Mobius.Table.Outside →₀ ℝ}

open Joint.Density (bridgeMatrix)

def twist (g : Group3) (Y : Flow.Family → ℝ) (v : Flow.Family) :=
  polarity g.2 v * Y (Cube.family g v)

theorem bridge_rotate (he : F.ends = b.ends)
    (hc : b.left = averaged s.system s.orthogonal e c)
    (hd : b.right = averaged s.system s.orthogonal e d)
    (g : Group3) (Y : Flow.Family → ℝ) (n : ℕ) :
    turned (rotation s e g) (bridgeMatrix F Y n) = bridgeMatrix F (twist g Y) n := by
  rw [turned,← kernel_bridge,← kernel_bridge,kernel_left s e he hd,kernel_right s e he hc]
  refine congrArg (kernel F) (funext fun v => funext fun w => ?_)
  rw [twist,polarity_ladder,family_ladder]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
