module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.List
import Mathlib.Tactic.Ring

/-! The orthogonal action on a band index can be transferred to its
endpoint without any permutation of the padded list of slots. -/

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

def tested (g : Group3) (f : Flow.Pattern → ℝ) (v : Flow.Pattern) :=
  factor g.2 v.color * f (pattern g v)

theorem front_action (he : F.ends = b.ends) (hc : b.left = averaged s.system s.orthogonal e c)
    (g : Group3) (j : κ) (f : Flow.Pattern → ℝ) :
    (∑ k, rotation s e g k j * ∑ i, F.ends.right k i * f (F.ends.inner i)) =
      ∑ i, F.ends.right j i * tested g f (F.ends.inner i) := by
  rw [he]
  simp only [front_read]
  rw [label_action s e g j hc]
  refine congrArg (fun u => linearCombination ℝ u (b.left j)) (funext fun w => ?_)
  rw [frontPrice,frontPrice,tested,Mark.Group.pattern_direct]
  exact mul_left_comm _ _ _

theorem rear_action (he : F.ends = b.ends) (hd : b.right = averaged s.system s.orthogonal e d)
    (g : Group3) (j : κ) (f : Flow.Pattern → ℝ) :
    (∑ k, rotation s e g k j * ∑ i, F.ends.left k i * f (F.ends.outer i)) =
      ∑ i, F.ends.left j i * tested g f (F.ends.outer i) := by
  rw [he]
  simp only [rear_read]
  rw [label_action s e g j hd]
  refine congrArg (fun u => linearCombination ℝ u (b.right j)) (funext fun w => ?_)
  rw [rearPrice,rearPrice,tested,Mark.Group.pattern_inverted,Mark.Group.reflect]
  exact mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
