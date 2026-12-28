module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Velocity
public import Mathlib.Analysis.Calculus.VectorField

/-! # Lie brackets of the coordinate conformal velocities

Work in the original lattice coordinates. In this convention both the
constant and quadratic velocities are negative. The vector field bracket
is `DW(V) - DV(W)`, the negative of the flux commutator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

open QFTInfra.Foundation Matrix VectorField
open StressTensor.Charge (Window)
open scoped ContDiff

namespace Ward.Velocity

theorem special_value (i : Fin 3) (x : Point 2) :
    (K i).field x = radius x ^ 2 • QFTInfra.CFT.axis i - (2*x i) • x := by
  change -WardFlux.specialField x i = _
  rw [WardFlux.specialField,neg_sub]

theorem diff_P (i : Fin 3) (x u : Point 2) : fderiv ℝ (P i).field x u = 0 := by
  simp [field]

theorem diff_D (x u : Point 2) : fderiv ℝ D.field x u = u := by
  simp [field]

theorem diff_M (i j : Fin 3) (x u : Point 2) :
    fderiv ℝ (M i j).field x u = u j • QFTInfra.CFT.axis i - u i • QFTInfra.CFT.axis j := by
  have hj := (hasFDerivAt_apply (𝕜 := ℝ) j x).smul_const (QFTInfra.CFT.axis (d := 2) i)
  have hi := (hasFDerivAt_apply (𝕜 := ℝ) i x).smul_const (QFTInfra.CFT.axis (d := 2) j)
  rw [show (M i j).field = _ from funext (rotation i j),(hj.fun_sub hi).fderiv]
  rfl

private theorem radius_derivative (x u : Point 2) :
    fderiv ℝ (fun z : Point 2 => radius z ^ 2) x u = 2 * (x ⬝ᵥ u) := by
  have he (j : Fin 3) :
      fderiv ℝ (fun z : Point 2 => radius z ^ 2) x (Pi.single j 1) = 2 * x j := by
    simpa only [id_eq,deriv_id',one_mul] using!
      Window.radial_partial (χ := id) contDiff_id x j
  rw [← ward_directional,dotProduct,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he,smul_eq_mul]
  ring

theorem diff_K (i : Fin 3) (x u : Point 2) :
    fderiv ℝ (K i).field x u =
      (2 * (x ⬝ᵥ u)) • QFTInfra.CFT.axis i - (2*x i) • u - (2*u i) • x := by
  have hr : ContDiff ℝ ∞ (fun z : Point 2 => radius z ^ 2) := Window.radius_square_smooth
  have h₁ := (hr.differentiable (by simp) x).hasFDerivAt.smul_const (QFTInfra.CFT.axis (d := 2) i)
  have h₂ := ((hasFDerivAt_apply (𝕜 := ℝ) i x).const_mul (2:ℝ)).fun_smul
    (hasFDerivAt_id (𝕜 := ℝ) x)
  simp only [id_eq] at h₂
  rw [show (K i).field = _ from funext (special_value i),(h₁.fun_sub h₂).fderiv]
  simp only [sub_apply,ContinuousLinearMap.smulRight_apply,add_apply,smul_apply,
    ContinuousLinearMap.proj_apply,ContinuousLinearMap.id_apply,smul_eq_mul,
    radius_derivative]
  module

private theorem dot_rotation (x : Point 2) (i j : Fin 3) : x ⬝ᵥ (M i j).field x = 0 := by
  rw [rotation,dotProduct_sub,dotProduct_smul,dotProduct_smul]
  simp [QFTInfra.CFT.axis,mul_comm]

private theorem dot_special (x : Point 2) (i : Fin 3) :
    x ⬝ᵥ (K i).field x = -x i * radius x ^ 2 := by
  rw [special_value,dotProduct_sub,dotProduct_smul,dotProduct_smul,← Geometry.radius_sq]
  simp [QFTInfra.CFT.axis]
  ring

private theorem direction_apply (i j : Fin 3) :
    QFTInfra.CFT.axis (d := 2) i j = if j = i then 1 else 0 := by
  simp [QFTInfra.CFT.axis,Pi.single_apply,eq_comm]

private theorem direction_apply' (i j : Fin 3) :
    QFTInfra.CFT.axis (d := 2) i j = if i = j then 1 else 0 := by
  simp only [direction_apply,eq_comm (a := j) (b := i)]

theorem bracket_DP (i : Fin 3) :
    lieBracket ℝ D.field (P i).field = -(P i).field := by
  funext x
  rw [lieBracket,diff_P,diff_D,zero_sub]
  rfl

theorem bracket_DM (i j : Fin 3) :
    lieBracket ℝ D.field (M i j).field = 0 := by
  funext x
  rw [lieBracket,diff_M,diff_D,rotation]
  change (x j • QFTInfra.CFT.axis i - x i • QFTInfra.CFT.axis j : Point 2) - _ = 0
  exact sub_self _

theorem bracket_DK (i : Fin 3) :
    lieBracket ℝ D.field (K i).field = (K i).field := by
  funext x
  rw [lieBracket,diff_K,diff_D,special_value,show D.field x = x from rfl,
    ← Geometry.radius_sq]
  module

theorem bracket_KP (i j : Fin 3) :
    lieBracket ℝ (K i).field (P j).field =
      (if i = j then (-2:ℝ) • D.field else 0) + (2:ℝ) • (M i j).field := by
  funext x
  rw [lieBracket,diff_P,diff_K,zero_sub,Pi.add_apply,Pi.smul_apply,rotation]
  have hh : x ⬝ᵥ QFTInfra.CFT.axis j = x j := by simp [QFTInfra.CFT.axis]
  rw [show (P j).field x = -QFTInfra.CFT.axis j from rfl,
    dotProduct_neg,hh,Pi.neg_apply,direction_apply]
  split_ifs <;> simp only [field,id_eq,Pi.smul_apply,Pi.zero_apply] <;> module

theorem bracket_KK (i j : Fin 3) :
    lieBracket ℝ (K i).field (K j).field = 0 := by
  by_cases h : i = j
  · subst j
    funext x
    rw [lieBracket,sub_self]
    rfl
  funext x
  rw [lieBracket,diff_K,diff_K,dot_special,dot_special,special_value,special_value]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,direction_apply,
    ite_eq_right h,ite_eq_right (Ne.symm h),Pi.zero_apply]
  module

theorem bracket_MP (i j k : Fin 3) :
    lieBracket ℝ (M i j).field (P k).field =
      (if i = k then (P j).field else 0) - (if j = k then (P i).field else 0) := by
  funext x
  rw [lieBracket,diff_P,diff_M]
  simp only [field,Pi.neg_apply,direction_apply,Pi.sub_apply]
  split_ifs <;> simp only [Pi.zero_apply,sub_eq_add_neg] <;> module

theorem bracket_MK (i j k : Fin 3) :
    lieBracket ℝ (M i j).field (K k).field =
      (if i = k then (K j).field else 0) - (if j = k then (K i).field else 0) := by
  funext x
  rw [lieBracket,diff_K,diff_M,dot_rotation,rotation,special_value]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [direction_apply' i k,direction_apply' j k,direction_apply k i,direction_apply k j]
  split_ifs <;> simp only [special_value,Pi.zero_apply,sub_eq_add_neg] <;> module

theorem bracket_axes (i j : Fin 3) :
    lieBracket ℝ (M (i+1) (i+2)).field (M (j+1) (j+2)).field = (M i j).field := by
  funext x
  rw [lieBracket,diff_M,diff_M,rotation,rotation,rotation]
  fin_cases i <;> fin_cases j <;>
    norm_num [QFTInfra.CFT.axis,Pi.single_apply,Fin.reduceAdd]

end Ward.Velocity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
