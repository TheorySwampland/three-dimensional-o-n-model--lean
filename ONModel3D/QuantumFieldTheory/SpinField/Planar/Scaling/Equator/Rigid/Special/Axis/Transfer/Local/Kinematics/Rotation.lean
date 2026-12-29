module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Kinematics
public import UniqueCFT.Conformal.Cap.Rotate

/-! Spatial rotation of the same joint Wightman vacuum, with the
ordinary cap angle in the null-coordinate geometry. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open Margin (wedgeCoordinates)
open Projection.Entire (System)
open Projection.Gevrey (windows)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.GNS.Spectrum
open Matrix

@[expose] def rotationMatrix (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  SpatialRotation.matrix (Circle.exp (-θ))

theorem rotationMatrix_proper (θ : ℝ) : IsProperOrthochronous (rotationMatrix θ) :=
  SpatialRotation.proper (Circle.exp (-θ))

theorem rotationMatrix_half (θ : ℝ) :
    let c := Real.cos (θ/2)
    let s := Real.sin (θ/2)
    rotationMatrix θ = !![1, 0, 0; 0, c^2-s^2, -(2*s*c); 0, 2*s*c, c^2-s^2] := by
  have hθ : θ = 2*(θ/2) := by ring
  have hc : Real.cos θ = Real.cos (θ/2)^2 - Real.sin (θ/2)^2 := by
    calc
      Real.cos θ = Real.cos (2*(θ/2)) := congrArg Real.cos hθ
      _ = _ := by
        rw [Real.cos_two_mul]
        nlinarith only [Real.sin_sq_add_cos_sq (θ/2)]
  have hs : Real.sin θ = 2 * Real.sin (θ/2) * Real.cos (θ/2) :=
    (congrArg Real.sin hθ).trans (Real.sin_two_mul (θ/2))
  have hre : (Circle.exp (-θ) : ℂ).re = Real.cos θ := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have him : (Circle.exp (-θ) : ℂ).im = -Real.sin θ := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  dsimp only [rotationMatrix, SpatialRotation.matrix]
  rw [hre, him, hc, hs, neg_neg]

theorem rotation_frame (θ : ℝ) (x : Point 2) :
    wedgeCoordinates (lorentzFrame (rotationMatrix θ) (rotationMatrix_proper θ) x) =
      UniqueCFT.Cap.rotate θ (wedgeCoordinates x) := by
  have he (y : Point 2) : UniqueCFT.Diamond.nullFrame y = wedgeCoordinates y := by
    rw [Margin.wedgeCoordinates_apply]
    rfl
  have hp : SpatialRotation.physical (Circle.exp (-θ)) x = rotationMatrix θ *ᵥ x := by rfl
  rw [lorentzFrame_apply, ← hp]
  simp only [← he, UniqueCFT.Cap.rotate]
  change UniqueCFT.Diamond.nullFrame (SpatialRotation.physical (Circle.exp (-θ)) x) =
    UniqueCFT.Diamond.nullFrame (SpatialRotation.physical (Circle.exp (-θ))
      (UniqueCFT.Diamond.nullFrame.symm (UniqueCFT.Diamond.nullFrame x)))
  rw [ContinuousLinearEquiv.symm_apply_apply]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (S : System A (windows (5/4))) (hw : A.Represents W) (hW : IsWightmanMultiplet W)

@[expose] def rotationMotion (θ : ℝ) : Motion E :=
  lorentz S.regular S.adjoint hw hW (rotationMatrix θ) (rotationMatrix_proper θ)

theorem rotation_vacuum (θ : ℝ) : rotationMotion S hw hW θ A.vacuum.val = A.vacuum.val :=
  lorentz_vacuum S.regular S.adjoint hw hW _ _

theorem rotation_image (θ : ℝ) (O : Region) (ho : IsOpen O) :
    conjugate (rotationMotion S hw hW θ) ((MagneticNet.net S).alg O) =
      (MagneticNet.net S).alg (UniqueCFT.Cap.rotate θ '' O) :=
  lorentz_image_of_coordinates S hw hW _ _ (rotation_frame θ) O ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
