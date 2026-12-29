module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Wedge.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Reversal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Mirror

/-! Spatial reflection and time reversal implement the wedge mirror in the reconstructed vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Wedge

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Reconstruction (timeMirror timeMirror_apply)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.GNS.Spectrum.Wick (Total)
open Critical.Vacuum (Word tests moment)
open Transfer (mapTests moment_mapTests wordAction wordAction_apply)
open scoped ComplexConjugate InnerProductSpace

def spatialTest (f : SchwartzMap (Point 2) ℂ) : SchwartzMap (Point 2) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ spatial f

theorem spatialTest_apply (f : SchwartzMap (Point 2) ℂ) (x : Point 2) :
    spatialTest f x = f (spatial x) := rfl

private theorem spatialTest_twice (f : SchwartzMap (Point 2) ℂ) :
    spatialTest (spatialTest f) = f :=
  SchwartzMap.ext fun x => by rw [spatialTest_apply,spatialTest_apply,spatial_twice]

private theorem spatialTest_star (f : SchwartzMap (Point 2) ℂ) :
    spatialTest (JointField.conjugate f) = JointField.conjugate (spatialTest f) :=
  SchwartzMap.ext fun x => by
    rw [spatialTest_apply,Critical.Vacuum.conjugate_apply,Critical.Vacuum.conjugate_apply,spatialTest_apply]

private theorem mapTests_twice {R : SchwartzMap (Point 2) ℂ → SchwartzMap (Point 2) ℂ}
    (hR : ∀ f, R (R f) = f) (w : Word 2 (Fin 2)) :
    mapTests R (mapTests R w) = w := by
  have he : ((fun a : JointField.Letter 2 (Fin 2) => (a.1,R a.2)) ∘
      fun a => (a.1,R a.2)) = id := funext fun a => Prod.ext rfl (hR a.2)
  simp only [mapTests,List.map_map,he,List.map_id]

variable {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

private theorem spatial_moment (hM : Reconstructs Q M W) (w : Word 2 (Fin 2)) :
    moment W (mapTests spatialTest w) = moment W w := by
  let f := SchwartzMap.productTensor (tests w)
  let g := spatialTensor f
  rw [moment_mapTests W _ w g _,moment]
  · exact spatial_wightman hM _ f
  · intro x
    simp only [g,f,spatialTensor_apply,SchwartzMap.productTensor_apply,spatialConfig_apply,spatialTest_apply]

/-- Coordinate frame of the wedge mirror in spacetime test coordinates. -/
def frame : Point 2 ≃L[ℝ] Point 2 := timeMirror.trans spatial

theorem frame_apply (x : Point 2) : frame x = ![-x 0,-x 1,x 2] := by
  ext i
  fin_cases i <;> simp [frame,spatial_apply,timeMirror_apply,QFTInfra.OsterwalderSchraderAxiom.timeReflection]

private theorem frame_twice (x : Point 2) : frame (frame x) = x := by
  rw [frame_apply (frame x),frame_apply x]
  ext i
  fin_cases i <;> simp

def test (f : SchwartzMap (Point 2) ℂ) : SchwartzMap (Point 2) ℂ :=
  timeReflected (spatialTest f)

theorem test_apply (f : SchwartzMap (Point 2) ℂ) (x : Point 2) :
    test f x = conj (f (frame x)) := by
  rw [test,timeReflected_apply,spatialTest_apply]
  rfl

private theorem test_twice (f : SchwartzMap (Point 2) ℂ) : test (test f) = f :=
  SchwartzMap.ext fun x => by rw [test_apply,test_apply,frame_twice,starRingEnd_self_apply]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)}

theorem conjugation (hM : Reconstructs Q M W)
    (hr : J.IsRegular) (had : ∀ i, J.adjoint i = i) (hw : J.Represents W) :
    ∃ C : Conjugation E, ∀ w, C.act (J.vector w) = J.vector (mapTests test w) := by
  obtain ⟨T,hT⟩ := magnetic_time_reversal_words hM hr hw had
  let A := wordAction hr had hw spatialTest_star (spatial_moment hM)
  have ha (w : Word 2 (Fin 2)) :
      A (J.vector w) = J.vector (mapTests spatialTest w) :=
    wordAction_apply hr had hw spatialTest_star (spatial_moment hM) w
  have hsurj : Function.Surjective A := (show Total J.vector from hr.cyclic).surjective A fun w =>
    ⟨J.vector (mapTests spatialTest w), (ha _).trans (congrArg J.vector (mapTests_twice spatialTest_twice w))⟩
  let U := LinearIsometryEquiv.ofSurjective A hsurj
  let V : E ≃ₗᵢ⋆[ℂ] E := U.trans T.act
  have hv (w : Word 2 (Fin 2)) : V (J.vector w) = J.vector (mapTests test w) := by
    change T.act (A (J.vector w)) = _
    rw [ha,hT]
    simp only [mapTests,List.map_map,Function.comp_def,test]
  let B : E →L[ℂ] E := V.toContinuousLinearEquiv.toContinuousLinearMap.comp
    V.toContinuousLinearEquiv.toContinuousLinearMap
  have hb : B = ContinuousLinearMap.id ℂ E := by
    apply ContinuousLinearMap.ext_on hr.cyclic
    rintro _ ⟨w,rfl⟩
    change V (V (J.vector w)) = J.vector w
    rw [hv,hv,mapTests_twice test_twice]
  refine ⟨⟨V,fun x => DFunLike.congr_fun hb x,?_⟩,hv⟩
  intro x y
  change ⟪T.act (U x),T.act (U y)⟫_ℂ = _
  rw [T.inner_eq,U.inner_map_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Wedge
end
