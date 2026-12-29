module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lift.Frame.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Kinematics

/-! The Poincaré motion acts covariantly on the magnetic net in its
original joint vacuum. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open UniqueCFT.Geometry
open Margin (wedgeCoordinates)
open Projection.Entire (System)
open Projection.Gevrey (windows)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (S : System A (windows (5/4))) (hw : A.Represents W) (hW : IsWightmanMultiplet W)

local notation "T" => translation S.regular S.adjoint hw hW

@[expose] def frame_motion (p : Wedge.Point) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hL : IsProperOrthochronous L) : Wedge.Motion E :=
  UniqueCFT.Modular.Table.translation T p * lorentz S.regular S.adjoint hw hW L hL

theorem frame_motion_vacuum (p : Wedge.Point) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hL : IsProperOrthochronous L) : frame_motion S hw hW p L hL A.vacuum.val = A.vacuum.val := by
  change (T).op p (lorentz S.regular S.adjoint hw hW L hL A.vacuum.val) = _
  rw [lorentz_vacuum,translation_vacuum]

theorem frame_motion_image (p : Wedge.Point) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hL : IsProperOrthochronous L) (O : Set Wedge.Point) (ho : IsOpen O) :
    Wedge.conjugate (frame_motion S hw hW p L hL) ((MagneticNet.net S).alg O) =
      (MagneticNet.net S).alg (frame p L hL '' O) := by
  let g (x : Wedge.Point) := wedgeCoordinates (lorentzFrame L hL (wedgeCoordinates.symm x))
  have hi := lorentz_image_of_coordinates S hw hW L hL (g := g)
    (fun x => by simp only [g,ContinuousLinearEquiv.symm_apply_apply]) O ho
  have ht := UniqueCFT.Modular.Table.translate_eq (N := MagneticNet.net S)
    (translation_covariant S.regular S.adjoint hw hW S) p (g '' O)
  rw [frame_motion,Wedge.conjugate_mul,hi,ht,Set.image_image]
  rfl

theorem frame_motion_implements (p : Wedge.Point) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hL : IsProperOrthochronous L) :
    ImplementsWords A (frame_motion S hw hW p L hL) (frame p L hL) := by
  let g (x : Wedge.Point) := wedgeCoordinates (lorentzFrame L hL (wedgeCoordinates.symm x))
  exact (translation_implements S.regular S.adjoint hw hW p).mul
    (lorentz_implements S.regular S.adjoint hw hW L hL (g := g)
      (fun x => by simp only [g,ContinuousLinearEquiv.symm_apply_apply]))

theorem frame_motion_one (p : Wedge.Point) :
    frame_motion S hw hW p 1 proper_one = UniqueCFT.Modular.Table.translation T p := by
  rw [frame_motion,lorentz_one,mul_one]

theorem frame_motion_mul (p q : Wedge.Point) {L M : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsProperOrthochronous L) (hM : IsProperOrthochronous M) :
    frame_motion S hw hW p L hL * frame_motion S hw hW q M hM =
      frame_motion S hw hW (wedgeCoordinates (lorentzFrame L hL (wedgeCoordinates.symm q)) + p)
        (L*M) (proper_mul hL hM) := by
  apply ((frame_motion_implements S hw hW p L hL).mul
    (frame_motion_implements S hw hW q M hM)).eq (frame_motion_implements S hw hW _ _ _) S.regular
  intro x
  exact congrArg (fun e : Wedge.Point ≃ₜ Wedge.Point => e x) (frame_trans p q hL hM)

theorem frame_motion_inv (p : Wedge.Point) {L : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsProperOrthochronous L) :
    (frame_motion S hw hW p L hL)⁻¹ =
      frame_motion S hw hW (-wedgeCoordinates (lorentzFrame (metricAdjoint L) (proper_adjoint hL)
        (wedgeCoordinates.symm p))) (metricAdjoint L) (proper_adjoint hL) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  calc
    _ = frame_motion S hw hW 0 1 proper_one := by
      apply ((frame_motion_implements S hw hW _ _ _).mul
        (frame_motion_implements S hw hW p L hL)).eq
        (frame_motion_implements S hw hW 0 1 proper_one) S.regular
      intro x
      change frame _ _ _ (frame p L hL x) = frame 0 1 proper_one x
      rw [← frame_symm p hL,Homeomorph.symm_apply_apply,frame_one]
      exact (add_zero x).symm
    _ = 1 := by
      rw [frame_motion_one]
      apply LinearIsometryEquiv.ext
      intro x
      change (T).op 0 x = x
      rw [Wedge.Translation.zero]
      rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
