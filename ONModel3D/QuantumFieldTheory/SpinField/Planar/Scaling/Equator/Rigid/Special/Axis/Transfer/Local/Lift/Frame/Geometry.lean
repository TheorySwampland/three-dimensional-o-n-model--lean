module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lorentz.Frame
import UniqueCFT.Field.Spectrum.Cone
import Mathlib.Tactic.Linarith

/-! Physical Poincaré transformations in the null-coordinate chart. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski Matrix
open UniqueCFT.Geometry
open Margin (wedgeCoordinates)

@[expose] def frame (p : Wedge.Point) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hL : IsProperOrthochronous L) : Wedge.Point ≃ₜ Wedge.Point :=
  ((wedgeCoordinates.symm.trans ((lorentzFrame L hL).trans wedgeCoordinates)).toHomeomorph).trans
    (Homeomorph.addRight p)

theorem frame_apply (p : Wedge.Point) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hL : IsProperOrthochronous L) (x : Wedge.Point) :
    frame p L hL x = wedgeCoordinates (lorentzFrame L hL (wedgeCoordinates.symm x)) + p := rfl

theorem frame_symm_apply (p : Wedge.Point) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hL : IsProperOrthochronous L) (x : Wedge.Point) :
    (frame p L hL).symm x =
      wedgeCoordinates ((lorentzFrame L hL).symm (wedgeCoordinates.symm (x-p))) := rfl

theorem frame_one (p : Wedge.Point) : frame p 1 proper_one = Homeomorph.addRight p := by
  apply Homeomorph.ext
  intro x
  rw [frame_apply, lorentzFrame_apply, one_mulVec, ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem frame_trans (p q : Wedge.Point) {L M : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsProperOrthochronous L) (hM : IsProperOrthochronous M) :
    (frame q M hM).trans (frame p L hL) =
      frame (wedgeCoordinates (lorentzFrame L hL (wedgeCoordinates.symm q)) + p)
        (L*M) (proper_mul hL hM) := by
  apply Homeomorph.ext
  intro x
  simp only [Homeomorph.trans_apply, frame_apply, lorentzFrame_apply,
    map_add, ContinuousLinearEquiv.symm_apply_apply, mulVec_mulVec, add_assoc]

theorem frame_symm (p : Wedge.Point) {L : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsProperOrthochronous L) :
    (frame p L hL).symm =
      frame (-wedgeCoordinates (lorentzFrame (metricAdjoint L) (proper_adjoint hL)
        (wedgeCoordinates.symm p))) (metricAdjoint L) (proper_adjoint hL) := by
  have h (x : Point 2) :
      (lorentzFrame L hL).symm x = lorentzFrame (metricAdjoint L) (proper_adjoint hL) x := by
    rw [lorentzFrame_symm_apply, lorentzFrame_apply]
  apply Homeomorph.ext
  intro x
  simp only [frame_symm_apply, h, frame_apply, sub_eq_add_neg, map_add, map_neg]

private theorem lorentz_square {L : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsProperOrthochronous L) (x : Point 2) : square (L *ᵥ x) = square x := by
  let η := metric ℝ 2
  change (L *ᵥ x) ⬝ᵥ (η *ᵥ (L *ᵥ x)) = x ⬝ᵥ (η *ᵥ x)
  calc
    _ = (η *ᵥ (L *ᵥ x)) ⬝ᵥ (L *ᵥ x) := dotProduct_comm _ _
    _ = x ⬝ᵥ (Lᵀ *ᵥ (η *ᵥ (L *ᵥ x))) := (dotProduct_transpose_mulVec _ _ _).symm
    _ = _ := by rw [mulVec_mulVec,mulVec_mulVec,hL.1.1]

private theorem chart_spacelike (x y : Point 2) :
    Wedge.spacelike (wedgeCoordinates x) (wedgeCoordinates y) ↔ Spacelike (x-y) := by
  rw [Margin.wedgeCoordinates_apply,Margin.wedgeCoordinates_apply,Wedge.spacelike_iff,
    Spacelike,UniqueCFT.GNS.Spectrum.square_eq,Fin.sum_univ_two]
  change (x 0-y 0)^2 < (x 1-y 1)^2 + (x 2-y 2)^2 ↔
    0 < -(x 0-y 0)^2 + ((x 1-y 1)^2 + (x 2-y 2)^2)
  constructor <;> intro h <;> linarith

theorem frame_spacelike (p : Wedge.Point) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hL : IsProperOrthochronous L) (x y : Wedge.Point) :
    Wedge.spacelike (frame p L hL x) (frame p L hL y) ↔ Wedge.spacelike x y := by
  have hadd (a b : Wedge.Point) : Wedge.spacelike (a+p) (b+p) ↔ Wedge.spacelike a b := by
    simp only [Wedge.spacelike,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub]
  have hxy := chart_spacelike (wedgeCoordinates.symm x) (wedgeCoordinates.symm y)
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply] at hxy
  rw [frame_apply,frame_apply,hadd,chart_spacelike,hxy,← map_sub,
    Spacelike,Spacelike,lorentzFrame_apply,lorentz_square hL]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
