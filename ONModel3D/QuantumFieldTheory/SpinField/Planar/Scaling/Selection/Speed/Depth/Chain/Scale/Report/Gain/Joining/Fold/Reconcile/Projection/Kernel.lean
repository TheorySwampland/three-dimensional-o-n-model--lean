module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Ladder
import Mathlib.Tactic.Ring

/-! Pass each band rotation through the endpoint sum on its own side.
The scalar kernel can inspect each individual ordered pair of patterns. -/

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

def kernel (F : Frame κ) (f : Flow.Pattern → Flow.Pattern → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun i j => ∑ v, F.ends.left i v *
    ∑ w, F.ends.right j w * f (F.ends.outer v) (F.ends.inner w)

omit [Fintype κ] in
theorem kernel_bridge (F : Frame κ) (Y : Flow.Family → ℝ) (n : ℕ) :
    kernel F (fun v w => Y (F.ladder v w n)) = bridgeMatrix F Y n := by
  ext i j
  simp only [kernel,bridgeMatrix,Matrix.of_apply,Fintype.sum_prod_type,smul_eq_mul,
    mul_sum,mul_assoc,Frame.bridge]

theorem kernel_left (he : F.ends = b.ends) (hd : b.right = averaged s.system s.orthogonal e d)
    (g : Group3) (f : Flow.Pattern → Flow.Pattern → ℝ) :
    (rotation s e g)ᵀ * kernel F f =
      kernel F (fun v w => factor g.2 v.color * f (pattern g v) w) := by
  ext i j
  let U (v : Flow.Pattern) := ∑ w, F.ends.right j w * f v (F.ends.inner w)
  rw [Matrix.mul_apply]
  refine (rear_action s e he hd g i U).trans ?_
  simp only [kernel,Matrix.of_apply,tested,U,mul_sum]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring

theorem kernel_right (he : F.ends = b.ends) (hc : b.left = averaged s.system s.orthogonal e c)
    (g : Group3) (f : Flow.Pattern → Flow.Pattern → ℝ) :
    kernel F f * rotation s e g =
      kernel F (fun v w => factor g.2 w.color * f v (pattern g w)) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [kernel,Matrix.of_apply]
  conv_lhs =>
    arg 2
    ext k
    rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  change _ = F.ends.left i v * (∑ w, F.ends.right j w *
    tested g (f (F.ends.outer v)) (F.ends.inner w))
  rw [← front_action s e he hc g j (f (F.ends.outer v)),mul_sum]
  exact sum_congr rfl fun k _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
