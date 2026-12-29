module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Action
import OSReconstruction.Wightman.Groups.Lorentz

/-! The proper Lorentz matrices in the Wightman convention act by
linear coordinate equivalences and inverse pullbacks of Schwartz tests. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical QFTInfra.Foundation QFTInfra.Foundation.Minkowski Matrix
open Projection (Inside)

private abbrev Matrix3 := Matrix (Fin 3) (Fin 3) ℝ

private def lorentzElement (L : Matrix3) (hL : IsProperOrthochronous L) : LorentzGroup 2 :=
  ⟨L, hL.1.1, hL.1.2, hL.2⟩

private theorem proper_of_element (L : LorentzGroup 2) :
    IsProperOrthochronous L.val :=
  ⟨⟨L.prop.1, L.prop.2.1⟩, L.prop.2.2⟩

theorem proper_one : IsProperOrthochronous (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  proper_of_element (1 : LorentzGroup 2)

theorem proper_mul {L M : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsProperOrthochronous L) (hM : IsProperOrthochronous M) : IsProperOrthochronous (L*M) :=
  proper_of_element (lorentzElement L hL * lorentzElement M hM)

theorem proper_adjoint {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsProperOrthochronous L) :
    IsProperOrthochronous (metricAdjoint L) :=
  proper_of_element (lorentzElement L hL)⁻¹

theorem adjoint_mul_left {L : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsProperOrthochronous L) : metricAdjoint L * L = 1 :=
  FullLorentzGroup.lorentz_inv_mul hL.1.1

private theorem adjoint_mul_right {L : Matrix3} (hL : IsProperOrthochronous L) :
    L * metricAdjoint L = 1 :=
  FullLorentzGroup.lorentz_mul_inv hL.1.1

private theorem adjoint_product {L M : Matrix3}
    (hL : IsProperOrthochronous L) (hM : IsProperOrthochronous M) :
    metricAdjoint (L * M) = metricAdjoint M * metricAdjoint L :=
  congrArg (fun g : LorentzGroup 2 => g.val)
    (mul_inv_rev (lorentzElement L hL) (lorentzElement M hM))

def lorentzFrame (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L) :
    Point 2 ≃L[ℝ] Point 2 :=
  LinearEquiv.toContinuousLinearEquiv
    { L.toLin' with
      invFun := (metricAdjoint L).toLin'
      left_inv := fun x => by
        change metricAdjoint L *ᵥ (L *ᵥ x) = x
        rw [mulVec_mulVec, adjoint_mul_left hL, one_mulVec]
      right_inv := fun x => by
        change L *ᵥ (metricAdjoint L *ᵥ x) = x
        rw [mulVec_mulVec, adjoint_mul_right hL, one_mulVec] }

theorem lorentzFrame_apply (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L)
    (x : Point 2) : lorentzFrame L hL x = L *ᵥ x := by rfl

theorem lorentzFrame_symm_apply (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L)
    (x : Point 2) : (lorentzFrame L hL).symm x = metricAdjoint L *ᵥ x := by rfl

def lorentzTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L)
    (f : SchwartzMap (Point 2) F) : SchwartzMap (Point 2) F :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (lorentzFrame L hL).symm f

theorem lorentzTest_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L)
    (f : SchwartzMap (Point 2) F) (x : Point 2) :
    lorentzTest L hL f x = f (metricAdjoint L *ᵥ x) := by rfl

theorem lorentzTest_inside {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsProperOrthochronous L)
    {D : Set (Point 2)} {f : RealTest} (hf : Inside D f) :
    Inside (lorentzFrame L hL '' D) (lorentzTest L hL f) := by
  let e := (lorentzFrame L hL).toHomeomorph
  refine ⟨hf.1.comp_homeomorph e.symm, ?_⟩
  change tsupport (⇑f ∘ e.symm) ⊆ e '' D
  rw [tsupport_comp_eq_preimage, e.preimage_symm]
  exact Set.image_mono hf.2

theorem lorentzTest_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : SchwartzMap (Point 2) F) : lorentzTest 1 proper_one f = f := by
  apply SchwartzMap.ext
  intro x
  have he : metricAdjoint (1 : Matrix3) = 1 := by
    simpa only [mul_one] using adjoint_mul_left proper_one
  rw [lorentzTest_apply, he, one_mulVec]

theorem lorentzTest_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L M : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsProperOrthochronous L) (hM : IsProperOrthochronous M)
    (f : SchwartzMap (Point 2) F) :
    lorentzTest (L*M) (proper_mul hL hM) f = lorentzTest L hL (lorentzTest M hM f) := by
  ext x
  simp only [lorentzTest_apply, adjoint_product hL hM, mulVec_mulVec]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
