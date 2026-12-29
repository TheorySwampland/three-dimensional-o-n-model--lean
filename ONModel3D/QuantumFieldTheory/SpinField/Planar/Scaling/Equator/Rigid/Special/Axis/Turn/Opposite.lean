module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Covariance
public import UniqueCFT.Geometry.Sector.Frame
import Mathlib.Tactic.Ring

/-! Locality for the opposite of the ordinary wedge, transported to the shifted frame. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn

open UniqueCFT.Cap UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Sector UniqueCFT.Geometry.Pulse UniqueCFT.GNS.Spectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} (H : Vacuum.Shift G) {R : ℝ → Motion E}
    (hR : ∀ θ (V : Region), IsOpen V →
      conjugate (R θ) (G.net.alg V) = G.net.alg (rotate θ '' V))

include H hR in
theorem frame_region (t θ : ℝ) :
    G.net.alg (frame t θ '' region 0) = G.net.alg (wedge t 0 θ) :=
  (frame_covariant H hR t θ (isOpen_region 0)).symm.trans (wedge_covariant H hR t θ)

include H hR in
theorem frame_opposite_le (t θ : ℝ) :
    G.net.alg (frame t θ '' opposite 0) ≤ (G.net.alg (wedge t 0 θ)).commutant := by
  rw [← frame_covariant H hR t θ (isOpen_opposite 0), ← wedge_covariant H hR t θ, conjugate_commutant]
  exact conjugate_mono _ (G.locality.opposite_le 0)

/-- The rotation by half a revolution in the wedge null coordinates. -/
theorem rotate_pi_apply (p : Point) : rotate Real.pi p = halfTurn p := by
  rw [rotate, SpatialRotation.coordinates, rotation_apply, Circle.coe_exp, Complex.ofReal_neg,
    neg_mul, Complex.exp_neg_pi_mul_I]
  simp only [neg_one_mul, Complex.neg_im, Complex.neg_re, position, time, ofSpaceTime, halfTurn]
  ext <;> ring

theorem rotate_pi : (rotate Real.pi : Point → Point) = halfTurn :=
  funext rotate_pi_apply

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn
