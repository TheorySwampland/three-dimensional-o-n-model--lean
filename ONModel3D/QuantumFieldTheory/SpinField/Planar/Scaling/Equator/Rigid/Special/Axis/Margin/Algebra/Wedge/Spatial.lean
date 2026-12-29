module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Rigidity
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import NonzeroQFT.RegularityNativeMirror
import NonzeroQFT.HankelMirrorVolume

/-! The Euclidean reflection of the longitudinal coordinate preserves the mixed magnetic densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Wedge

open Critical Critical.Interaction Filter MeasureTheory Matrix
open Critical.Rotation (productTest productTest_apply probes probes_bump radius_tendsto moment_product)
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror coordinateFieldMirror_reflect_apply
  coordinateFieldMirror_reflect_isometry IsUnitBumpAt)
open scoped Topology

/-- The longitudinal spatial reflection fixes both the Euclidean and Lorentzian time coordinate. -/
def spatial : Point 2 ≃L[ℝ] Point 2 := (coordinateFieldMirror 1).reflect

theorem spatial_apply (x : Point 2) (j : Fin 3) : spatial x j = if j = 1 then -x j else x j :=
  coordinateFieldMirror_reflect_apply 1 j x

theorem spatial_twice : Function.Involutive spatial := (coordinateFieldMirror 1).reflect_involutive

def spatialConfig (n : ℕ) : Config 2 n ≃L[ℝ] Config 2 n :=
  ContinuousLinearEquiv.piCongrRight fun _ => spatial

theorem spatialConfig_apply {n : ℕ} (x : Config 2 n) (i : Fin n) :
    spatialConfig n x i = spatial (x i) := rfl

theorem spatialConfig_preserving (n : ℕ) : MeasurePreserving (spatialConfig n) volume volume :=
  volume_preserving_pi fun _ => (coordinateFieldMirror 1).measurePreserving_reflect

def spatialTensor {n : ℕ} (f : Test 2 n) : Test 2 n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (spatialConfig n) f

theorem spatialTensor_apply {n : ℕ} (f : Test 2 n) (x : Config 2 n) :
    spatialTensor f x = f (spatialConfig n x) := rfl

private def spatialMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,0;0,-1,0;0,0,1]

private theorem spatialMatrix_eq (x : Point 2) : spatialMatrix *ᵥ x = spatial x := by
  ext i
  fin_cases i <;> simp [spatialMatrix,spatial_apply,mulVec,dotProduct,Fin.sum_univ_three]

private theorem spatialMatrix_orthogonal : spatialMatrix.transpose * spatialMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [spatialMatrix,Matrix.mul_apply,Fin.sum_univ_three]

variable {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

theorem spatial_schwinger (hM : Reconstructs Q M W) {n : ℕ} (l : Fin n → Fin 2) (f : Test 2 n) :
    M n l (spatialTensor f) = M n l f := by
  apply hM.2.1.euclidean n l spatialMatrix 0 spatialMatrix_orthogonal f
  intro x
  simp only [spatialTensor_apply,add_zero]
  apply congrArg f
  funext i
  exact (spatialMatrix_eq (x i)).symm

theorem spatial_kernel (hM : Reconstructs Q M W) {n : ℕ} (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Function.Injective x) :
    Equator.Magnetic.kernel Q n l (spatialConfig n x) = Equator.Magnetic.kernel Q n l x := by
  let F (k : ℕ) := probes x k
  let G (k : ℕ) (i : Fin n) := (coordinateFieldMirror 1).reflectTest (F k i)
  have hG (k : ℕ) (i : Fin n) : IsUnitBumpAt (G k i) (spatialConfig n x i) (Rotation.radius k) :=
    (probes_bump x k i).reflect_of_isometry (coordinateFieldMirror_reflect_isometry 1)
  have hx' : Function.Injective (spatialConfig n x) := spatial.injective.comp hx
  have hk := (Equator.Projection.intrinsic hM).1
  refine tendsto_nhds_unique_of_eventuallyEq
    (FirstZero.Ball.word_limit hM.1 hk l hx' radius_tendsto hG)
    (FirstZero.Ball.word_limit hM.1 hk l hx radius_tendsto (probes_bump x))
    (.of_forall fun k => ?_)
  have he : productTest (G k) = spatialTensor (productTest (F k)) := by
    apply SchwartzMap.ext
    intro y
    simp only [productTest_apply,spatialTensor_apply,spatialConfig_apply]
    rfl
  apply Complex.ofReal_injective
  change (FirstZero.Ball.RealWord Q l (G k) : ℂ) = (FirstZero.Ball.RealWord Q l (F k) : ℂ)
  refine (moment_product hM.1 l (G k)).symm.trans ?_
  rw [he,spatial_schwinger hM]
  exact moment_product hM.1 l (F k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Wedge
end
