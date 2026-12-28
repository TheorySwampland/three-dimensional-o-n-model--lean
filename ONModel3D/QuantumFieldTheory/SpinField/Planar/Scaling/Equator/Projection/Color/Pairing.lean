module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Definition.Scaling
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tensor
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.WickEntry

/-!
# Internal permutations in the joint reconstruction

The real law fixes all labelled moments. Tensor density and uniqueness
of each ordered Wick continuation give the same permutation symmetry
on real-time distributions and on the word Gram matrix.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Color

open Critical Critical.Interaction Critical.Vacuum QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Rotation (productTest productTest_apply moment_product)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eq_of_eqOn_realTensors)
open MeasureTheory

variable {μ : FieldLaw 2} {B : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    (ho : OrthogonalLaw μ) (e : Equiv.Perm (Fin 2)) {n : ℕ}

include ho

theorem mixed (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    mixedMoment μ (fun i => componentTest (e (l i)) (f i)) =
    mixedMoment μ (fun i => componentTest (l i) (f i)) := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let R : SpinTest 2 →L[ℝ] SpinTest 2 :=
    SchwartzMap.postcompCLM U.toContinuousLinearEquiv.toContinuousLinearMap
  have he (k : Fin 2) (g : RealTest) :
      R (componentTest k g) = componentTest (N := 2) (e k) g := by
    apply SchwartzMap.ext
    intro x
    change U (g x • EuclideanSpace.single k 1) = g x • EuclideanSpace.single (e k) 1
    rw [map_smul, EuclideanSpace.piLpCongrLeft_single]
  have hR : Continuous (fun ω : Field 2 => ω.comp R) := (R.precomp ℝ).continuous
  have hmap : μ.map (fun ω => ω.comp R) = μ := ho U
  have hc : Continuous (fun ω : Field 2 => ∏ i, ω (componentTest (l i) (f i))) :=
    continuous_finsetProd _ fun _ _ => continuous_eval_const _
  unfold mixedMoment
  conv_rhs => rw [← hmap, ProbabilityMeasure.toMeasure_map,
    integral_map hR.measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [ContinuousLinearMap.comp_apply, he]

theorem moments (hm : RepresentsMoments μ B) (l : Fin n → Fin 2) :
    B n (e ∘ l) = B n l := by
  apply eq_of_eqOn_realTensors jointTensorDensity
  intro f t ht
  have he : t = productTest f := SchwartzMap.ext fun x => (ht x).trans (productTest_apply f x).symm
  rw [he]
  exact (moment_product hm (e ∘ l) f).trans
    ((congrArg Complex.ofReal (mixed ho e l f)).trans (moment_product hm l f).symm)

variable (hm : Reconstructs μ B W)
include hm

theorem distribution (l : Fin n → Fin 2) : W n (e ∘ l) = W n l := by
  have h := Reconstruction.wickEntry hm.2.2.1 n (e ∘ l)
  rw [moments ho e hm.1 l] at h
  exact ContinuousLinearMap.ext fun f =>
    congrFun (h.unique (Reconstruction.wickEntry hm.2.2.1 n l)) f

def permute (e : Equiv.Perm (Fin 2)) (u : Word 2 (Fin 2)) : Word 2 (Fin 2) :=
  u.map fun a => (e a.1, a.2)

theorem expectation (u : Word 2 (Fin 2)) : moment W (permute e u) = moment W u := by
  have he : permute e u = make (e ∘ labels u) (tests u) := by
    conv_lhs => rw [← make_labels_tests u]
    simp only [permute, make, List.map_ofFn]
    rfl
  rw [he, moment_make, distribution ho e hm]
  rfl

theorem inner (u v : Word 2 (Fin 2)) :
    pairing W (permute e u) (permute e v) = pairing W u v := by
  rw [pairing, pairing, ← expectation ho e hm (reverseAdjoint u ++ v)]
  simp only [permute, reverseAdjoint, List.map_append, ← List.map_reverse, List.map_map]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Color
end
