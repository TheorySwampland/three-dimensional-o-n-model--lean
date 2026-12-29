module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Action.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Coordinates
public import UniqueCFT.Geometry.Wedge.Translation
import NonzeroQFT.EuclideanTranslationTest

/-! Spacetime translations of the joint Wightman realization in wedge coordinates. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical.Vacuum QFTInfra.Foundation QFTInfra.WightmanAxiom
open Margin (wedgeCoordinates)
open UniqueCFT.Geometry
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_schwartz_shift)

@[expose] def shiftTest (a : Wedge.Point) (f : Window 2) : Window 2 :=
  f.compSubConstCLM ℝ (wedgeCoordinates.symm a)

theorem shiftTest_apply (a : Wedge.Point) (f : Window 2) (x : Point 2) :
    shiftTest a f x = f (x - wedgeCoordinates.symm a) := rfl

private theorem shiftTest_conjugate (a : Wedge.Point) (f : Window 2) :
    shiftTest a (JointField.conjugate f) = JointField.conjugate (shiftTest a f) :=
  SchwartzMap.ext fun _ => rfl

private theorem shiftTests_zero (w : Word 2 (Fin 2)) : mapTests (shiftTest 0) w = w := by
  have hf (f : Window 2) : shiftTest 0 f = f :=
    SchwartzMap.ext fun x => by rw [shiftTest_apply, map_zero, sub_zero]
  simp [mapTests, hf]

private theorem shiftTests_add (a b : Wedge.Point) (w : Word 2 (Fin 2)) :
    mapTests (shiftTest (a+b)) w = mapTests (shiftTest a) (mapTests (shiftTest b) w) := by
  simp only [mapTests, List.map_map]
  congr 1
  funext v
  refine Prod.ext rfl ?_
  exact SchwartzMap.ext fun x => by
    simp only [Function.comp_apply, shiftTest_apply, map_add, sub_add_eq_sub_sub]

variable {W : JointDistribution 2 (Fin 2)}

private theorem shiftMoment (hW : IsWightmanMultiplet W) (a : Wedge.Point)
    (w : Word 2 (Fin 2)) : moment W (mapTests (shiftTest a) w) = moment W w := by
  let p := wedgeCoordinates.symm a
  let f := SchwartzMap.productTensor (tests w)
  let g := f.compSubConstCLM ℝ (fun _ => p)
  have hg (x : Config 2 w.length) : g x = ∏ i, shiftTest a (tests w i) (x i) := by
    simp only [g, f, SchwartzMap.compSubConstCLM_apply, SchwartzMap.productTensor_apply, shiftTest_apply,
      Pi.sub_apply, p]
  rw [moment_mapTests W _ w g hg, moment]
  exact hW.translation _ _ (-p) f g fun x => by
    rw [SchwartzMap.compSubConstCLM_apply]
    exact congrArg f (funext fun i => sub_eq_add_neg (x i) p)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)}
    (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (hW : IsWightmanMultiplet W)

private def translationIsometry (a : Wedge.Point) : E →ₗᵢ[ℂ] E :=
  wordAction hr had hw (shiftTest_conjugate a) (shiftMoment hW a)

private theorem translationIsometry_apply (a : Wedge.Point) (w : Word 2 (Fin 2)) :
    translationIsometry hr had hw hW a (A.vector w) = A.vector (mapTests (shiftTest a) w) :=
  wordAction_apply hr had hw (shiftTest_conjugate a) (shiftMoment hW a) w

def translation : Wedge.Translation E where
  op a := (translationIsometry hr had hw hW a).toContinuousLinearMap
  zero := by
    apply ContinuousLinearMap.ext_on hr.cyclic
    rintro _ ⟨w, rfl⟩
    change translationIsometry hr had hw hW 0 (A.vector w) = A.vector w
    rw [translationIsometry_apply, shiftTests_zero]
  add a b := by
    apply ContinuousLinearMap.ext_on hr.cyclic
    rintro _ ⟨w, rfl⟩
    change translationIsometry hr had hw hW (a+b) (A.vector w) =
      translationIsometry hr had hw hW a (translationIsometry hr had hw hW b (A.vector w))
    simp only [translationIsometry_apply, shiftTests_add]
  iso a := (translationIsometry hr had hw hW a).isometry
  strong x := by
    apply Continuous.continuousAt
    exact continuous_wordAction hr had hw shiftTest_conjugate (shiftMoment hW)
      (fun f => (continuous_schwartz_shift f).comp wedgeCoordinates.symm.continuous) x

theorem translation_word (a : Wedge.Point) (w : Word 2 (Fin 2)) :
    (translation hr had hw hW).op a (A.vector w) = A.vector (mapTests (shiftTest a) w) :=
  translationIsometry_apply hr had hw hW a w

theorem translation_vacuum (a : Wedge.Point) :
    (translation hr had hw hW).op a A.vacuum.val = A.vacuum.val :=
  translation_word hr had hw hW a []

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
