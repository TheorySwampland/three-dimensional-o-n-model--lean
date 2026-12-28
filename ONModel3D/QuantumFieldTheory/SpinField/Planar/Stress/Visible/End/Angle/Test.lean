module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Turn
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The angular derivative of a magnetic test. Rotating the points
by a positive angle acts on the test by the inverse rotation. Its
infinitesimal variation stays in the original support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open Insertion.Radial (plane plane_add plane_deriv plane_zero plane_mulVec)

variable {i j : Fin 3}

def coord (i : Fin 3) : Point 2 →L[ℝ] ℝ := ContinuousLinearMap.proj i

def angleTest (i j : Fin 3) : RealTest →L[ℝ] RealTest :=
  (SchwartzMap.smulLeftCLM ℝ (coord i)).comp (wardPartial ℝ j) -
    (SchwartzMap.smulLeftCLM ℝ (coord j)).comp (wardPartial ℝ i)

theorem angleTest_apply (i j : Fin 3) (f : RealTest) (y : Point 2) :
    angleTest i j f y = fderiv ℝ f y (y i • axis j - y j • axis i) := by
  simp only [angleTest, sub_apply, ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply (coord i).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (coord j).hasTemperateGrowth,
    wardPartial_apply, map_sub, map_smul]
  rfl

theorem angleTest_support (i j : Fin 3) (f : RealTest) :
    tsupport ⇑(angleTest i j f) ⊆ tsupport ⇑f := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra h
  apply Function.mem_support.mp hx
  rw [angleTest_apply, fderiv_of_notMem_tsupport ℝ h]
  rfl

theorem angleTest_deriv_zero (i j : Fin 3) (f : RealTest) (x : Point 2) :
    HasDerivAt (fun θ : ℝ => f (plane i j (-θ) x)) (angleTest i j f x) 0 := by
  have hd : HasDerivAt (fun θ : ℝ => plane i j (-θ) x) (x i • axis j - x j • axis i) 0 := by
    have he := (plane_deriv i j x).scomp_of_eq 0 (hasDerivAt_id' (0 : ℝ)).neg (by simp)
    rw [neg_smul, one_smul, neg_sub] at he
    exact he
  have hf : HasFDerivAt f (fderiv ℝ f x) (plane i j (-(0:ℝ)) x) := by
    rw [neg_zero, plane_zero]
    exact f.differentiableAt.hasFDerivAt
  rw [angleTest_apply]
  exact hf.comp_hasDerivAt 0 hd

theorem angleTest_deriv (hij : i ≠ j) (f : RealTest) (x : Point 2) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => f (plane i j (-t) x)) (angleTest i j f (plane i j (-θ) x)) θ := by
  have h := angleTest_deriv_zero i j f (plane i j (-θ) x)
  have hd := HasDerivAt.comp_sub_const θ θ (show HasDerivAt
    (fun t : ℝ => f (plane i j (-t) (plane i j (-θ) x)))
      (angleTest i j f (plane i j (-θ) x)) (θ-θ) from (sub_self θ).symm ▸ h)
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← plane_add hij, show -(t-θ) + -θ = -t by ring]

theorem angleTest_place (i j : Fin 3) (Δ : ℝ) (r : Spacing) (f : RealTest) :
    angleTest i j (placeTest Δ r 0 f) = placeTest Δ r 0 (angleTest i j f) := by
  apply SchwartzMap.ext
  intro z
  obtain ⟨y,hy⟩ := (Dilation.space r).surjective z
  change r.val • y = z at hy
  rw [← hy, placeTest_zero]
  refine (angleTest_deriv_zero i j _ _).unique ?_
  refine ((angleTest_deriv_zero i j f y).const_mul _).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← plane_mulVec, Matrix.mulVec_smul, plane_mulVec, placeTest_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
