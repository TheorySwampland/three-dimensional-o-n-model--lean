module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Boost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tilt
public import NonzeroQFT.AngularVolume
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! At an imaginary boost the lifted point is the usual Euclidean rotation.
The exchange of the spatial axes identifies this rotation with the angular
action on the Euclidean law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Complex Filter MeasureTheory Set Matrix
open QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationPointEquiv rotationConfigEquiv
  measurePreserving_rotationConfigEquiv)
open scoped Topology Matrix

/-- Rotation in the Wightman coordinates. -/
def angleMatrix (θ : ℝ) : Stress.Tensor :=
  !![Real.cos θ,Real.sin θ,0;-Real.sin θ,Real.cos θ,0;0,0,1]

theorem angle_orthogonal (θ : ℝ) : (angleMatrix θ)ᵀ * angleMatrix θ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [angleMatrix,Real.cos_sq_add_sin_sq,Real.sin_sq_add_cos_sq,← sq] <;> ring

def anglePoint (θ : ℝ) : Point 2 ≃L[ℝ] Point 2 := rotationPointEquiv _ (angle_orthogonal θ)

theorem anglePoint_zero (θ : ℝ) (x : Point 2) : anglePoint θ x 0 = height θ x := by
  change (angleMatrix θ *ᵥ x) 0 = _
  simp [angleMatrix,height,mulVec,dotProduct,Fin.sum_univ_succ,mul_comm]

theorem anglePoint_one (θ : ℝ) (x : Point 2) :
    anglePoint θ x 1 = -Real.sin θ * x 0 + Real.cos θ * x 1 := by
  change (angleMatrix θ *ᵥ x) 1 = _
  simp [angleMatrix,mulVec,dotProduct,Fin.sum_univ_succ]

theorem anglePoint_two (θ : ℝ) (x : Point 2) : anglePoint θ x 2 = x 2 := by
  change (angleMatrix θ *ᵥ x) 2 = _
  simp [angleMatrix,mulVec,dotProduct,Fin.sum_univ_succ]

theorem anglePoint_symm (θ : ℝ) (x : Point 2) : (anglePoint θ).symm x = anglePoint (-θ) x := by
  change (angleMatrix θ)ᵀ *ᵥ x = angleMatrix (-θ) *ᵥ x
  rw [show (angleMatrix θ)ᵀ = angleMatrix (-θ) by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [angleMatrix]]

theorem angle_swap (θ : ℝ) (x : Point 2) :
    anglePoint θ (swapPoint x) = swapPoint (tiltMatrix θ *ᵥ x) := by
  ext i
  fin_cases i
  · change anglePoint θ (swapPoint x) 0 = swapPoint (tiltMatrix θ *ᵥ x) 0
    rw [anglePoint_zero,height,swapPoint_zero,swapPoint_one,swapPoint_zero,tiltMatrix_zero]
    ring
  · change anglePoint θ (swapPoint x) 1 = swapPoint (tiltMatrix θ *ᵥ x) 1
    rw [anglePoint_one,swapPoint_zero,swapPoint_one,swapPoint_one,tiltMatrix_two]
  · change anglePoint θ (swapPoint x) 2 = swapPoint (tiltMatrix θ *ᵥ x) 2
    rw [anglePoint_two,swapPoint_two,swapPoint_two,tiltMatrix_one]

theorem lifted_angle (θ : ℝ) (x : Point 2) :
    lifted (θ * I) x = lifted 0 (anglePoint θ x) := by
  ext i : 1
  fin_cases i
  · simp [lifted,anglePoint_zero,height,cosh_mul_I,sinh_mul_I,← ofReal_cos,← ofReal_sin]
    ring
  · simp [lifted,anglePoint_one,cosh_mul_I,sinh_mul_I,← ofReal_cos,← ofReal_sin]
    linear_combination (Real.sin θ * (x 0 : ℂ)) * I_mul_I
  · exact (congrArg Complex.ofReal (anglePoint_two θ x)).symm

/-- Read a real test after the rotation. -/
def angleTest (θ : ℝ) (f : RealTest) : RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (anglePoint θ).symm f

theorem angleTest_apply (θ : ℝ) (f : RealTest) (x : Point 2) :
    angleTest θ f x = f ((anglePoint θ).symm x) := rfl

theorem angleTest_support (θ : ℝ) (f : RealTest) {x : Point 2} :
    x ∈ tsupport ⇑(angleTest θ f) ↔ (anglePoint θ).symm x ∈ tsupport ⇑f := by
  change x ∈ tsupport (⇑f ∘ (anglePoint θ).symm.toHomeomorph) ↔ _
  rw [tsupport_comp_eq_preimage]
  rfl

theorem angleTest_read (w : Field 2) (θ : ℝ) (i : Fin 2) (f : RealTest) :
    w (componentTest i (swapTest (angleTest θ f))) = tiltField θ w (componentTest i (swapTest f)) := by
  rw [tiltField_apply]
  refine congrArg w (SchwartzMap.ext fun x => ?_)
  rw [tiltTest_apply]
  refine congrArg (fun c : ℝ => c • EuclideanSpace.single i (1:ℝ))
    (show swapTest (angleTest θ f) x = swapTest f (tiltMatrix (-θ) *ᵥ x) from ?_)
  rw [swapTest_apply,angleTest_apply,swapTest_apply,anglePoint_symm,angle_swap]

theorem laplace_angle {m : ℕ} (θ : ℝ) (g g' : Test 2 m)
    (h : ∀ x, g' (fun i => anglePoint θ (x i)) = g x) (p : Config 2 m) :
    laplace g (θ * I) p = laplace g' 0 p := by
  rw [laplace,laplace]
  let T : Config 2 m ≃L[ℝ] Config 2 m := rotationConfigEquiv _ (angle_orthogonal θ)
  have ht : MeasurePreserving T := measurePreserving_rotationConfigEquiv _ (angle_orthogonal θ)
  conv_rhs => rw [← ht.integral_comp T.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hx : g' (T x) = g x := h x
  dsimp only [Function.comp_apply]
  rw [hx]
  simp_rw [lifted_angle]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
