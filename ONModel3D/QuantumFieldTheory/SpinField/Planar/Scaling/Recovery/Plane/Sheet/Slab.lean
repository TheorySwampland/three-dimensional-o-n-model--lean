module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Multiply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Step

/-! A bounded classical observation inserted between two whole-plane
readings. Translation of the right endpoint gives the slab height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet

open Scaling MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time.Light.Plane (Whole timeTranslate timeTranslate_add timeTranslate_zero)
open scoped ComplexInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (w : ℕ) (F : SpinConfiguration 2 → ℝ) (hF : Measurable F) (hb : ∀ σ, |F σ| ≤ 1)

local notation "E" => (lpMeas ℂ ℂ face 2 ν.toMeasure)

def slab : Whole ν →L[ℂ] Whole ν :=
  (E).orthogonalProjectionOnto.comp ((mul ν.toMeasure F hF hb).comp
    ((timeTranslate hν w).toContinuousLinearMap.comp (E).subtypeL))

theorem slab_apply (x : Whole ν) :
    slab hν w F hF hb x = (E).orthogonalProjectionOnto
      (mul ν.toMeasure F hF hb (timeTranslate hν w x.val)) := rfl

theorem slab_norm : ‖slab hν w F hF hb‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul,slab_apply]
  refine (Submodule.norm_orthogonalProjectionOnto_apply_le _ _).trans ?_
  refine ((mul ν.toMeasure F hF hb).le_of_opNorm_le (mul_norm _ _ _ _) _).trans ?_
  rw [one_mul,LinearIsometry.norm_map]
  exact le_rfl

theorem slab_inner (x y : Whole ν) :
    ⟪x,slab hν w F hF hb y⟫ =
      ⟪x.val,mul ν.toMeasure F hF hb (timeTranslate hν w y.val)⟫ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _

theorem slab_adjoint_apply (x : Whole ν) :
    (slab hν w F hF hb).adjoint x = (E).orthogonalProjectionOnto
      (timeTranslate hν (-(w : ℤ)) (mul ν.toMeasure F hF hb x.val)) := by
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,slab_inner,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    ← (timeTranslate hν (w:ℤ)).inner_map_map
      (timeTranslate hν (-(w:ℤ)) (mul ν.toMeasure F hF hb x.val)) y.val,
    timeTranslate_add,add_neg_cancel,timeTranslate_zero,
    ← ContinuousLinearMap.adjoint_inner_left,mul_adjoint]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet
end
