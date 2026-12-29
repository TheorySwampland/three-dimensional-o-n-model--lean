module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lorentz.Frame

/-! Lorentz transformations of all vacuum words determine unitary
operators in the joint Wightman Hilbert space. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical.Vacuum QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom Matrix
open UniqueCFT.Geometry
open UniqueCFT.GNS.Spectrum.Wick (Total)

private theorem lorentzTest_conjugate (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hL : IsProperOrthochronous L) (f : Window 2) :
    lorentzTest L hL (JointField.conjugate f) = JointField.conjugate (lorentzTest L hL f) :=
  SchwartzMap.ext fun x => by
    rw [lorentzTest_apply, conjugate_apply, conjugate_apply, lorentzTest_apply]

variable {W : JointDistribution 2 (Fin 2)}

private theorem lorentzMoment (hW : IsWightmanMultiplet W) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hL : IsProperOrthochronous L) (w : Word 2 (Fin 2)) :
    moment W (mapTests (lorentzTest L hL) w) = moment W w := by
  let f := SchwartzMap.productTensor (tests w)
  let g := SchwartzMap.productTensor (fun i => lorentzTest L hL (tests w i))
  rw [moment_mapTests W _ w g (SchwartzMap.productTensor_apply _), moment]
  apply hW.lorentz _ _ L hL f g
  intro x
  simp only [g, f, SchwartzMap.productTensor_apply, lorentzTest_apply]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)}
    (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (hW : IsWightmanMultiplet W)

def lorentz (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L) : Wedge.Motion E := by
  let C := lorentzTest (F := ℂ) L hL
  let U := wordAction hr had hw (lorentzTest_conjugate L hL) (lorentzMoment hW L hL)
  refine LinearIsometryEquiv.ofSurjective U ((show Total A.vector from hr.cyclic).surjective U ?_)
  intro w
  let R := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (F := ℂ) (lorentzFrame L hL)
  have h (f : Window 2) : C (R f) = f := by
    apply SchwartzMap.ext
    intro x
    change lorentzTest L hL (R f) x = f x
    rw [lorentzTest_apply, ← lorentzFrame_symm_apply L hL]
    change f (lorentzFrame L hL ((lorentzFrame L hL).symm x)) = f x
    rw [ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨A.vector (mapTests R w), ?_⟩
  change wordAction hr had hw (lorentzTest_conjugate L hL) (lorentzMoment hW L hL)
    (A.vector (mapTests R w)) = _
  rw [wordAction_apply]
  change A.vector (mapTests C (mapTests R w)) = A.vector w
  have he : ((fun a : JointField.Letter 2 (Fin 2) => (a.1, C a.2)) ∘
      fun a => (a.1, R a.2)) = id := funext fun a => Prod.ext rfl (h a.2)
  simp only [mapTests, List.map_map, he, List.map_id]

theorem lorentz_word (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L)
    (w : Word 2 (Fin 2)) :
    lorentz hr had hw hW L hL (A.vector w) = A.vector (mapTests (lorentzTest L hL) w) := by
  exact wordAction_apply hr had hw (lorentzTest_conjugate L hL) (lorentzMoment hW L hL) w

theorem lorentz_vacuum (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L) :
    lorentz hr had hw hW L hL A.vacuum.val = A.vacuum.val :=
  lorentz_word hr had hw hW L hL []

omit [CompleteSpace E] in
theorem motion_ext_on_words (hr : A.IsRegular) {U V : Wedge.Motion E}
    (h : ∀ w : Word 2 (Fin 2), U (A.vector w) = V (A.vector w)) : U = V := by
  have he : U.toLinearIsometry.toContinuousLinearMap = V.toLinearIsometry.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on hr.cyclic
    rintro _ ⟨w, rfl⟩
    exact h w
  exact DFunLike.ext _ _ fun x => congrArg (fun B : E →L[ℂ] E => B x) he

theorem lorentz_one : lorentz hr had hw hW 1 proper_one = 1 := by
  apply motion_ext_on_words hr
  intro w
  change lorentz hr had hw hW 1 proper_one (A.vector w) = A.vector w
  rw [lorentz_word]
  simp [mapTests, lorentzTest_one]

theorem lorentz_mul {L M : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsProperOrthochronous L) (hM : IsProperOrthochronous M) :
    lorentz hr had hw hW (L*M) (proper_mul hL hM) =
      lorentz hr had hw hW L hL * lorentz hr had hw hW M hM := by
  apply motion_ext_on_words hr
  intro w
  change lorentz hr had hw hW (L*M) (proper_mul hL hM) (A.vector w) =
    lorentz hr had hw hW L hL (lorentz hr had hw hW M hM (A.vector w))
  simp only [lorentz_word, mapTests, List.map_map]
  apply congrArg A.vector
  apply congrArg (fun σ : JointField.Letter 2 (Fin 2) → JointField.Letter 2 (Fin 2) => w.map σ)
  funext a
  exact Prod.ext rfl (lorentzTest_mul hL hM a.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
