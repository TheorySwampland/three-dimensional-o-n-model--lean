module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Tilt.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Scan
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Rotation.Swap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Positive.Angle

/-! Absorb the signed vertical action into a positive exponential and
a common scalar. Convert the individual terms to the two angular
integrals used in the linear comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Tilt

open MeasureTheory StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge
open Endpoint.Fold (law first second)
open Endpoint.Fold.Step (insert)

variable {I E : Type} [Fintype I]

private theorem shift (v : I → ℝ) (z : Sample I) :
    tilt v (doubleAngles I z) =
      Real.exp (-(∑ i, 2 * |v i|)) * NormedSpace.exp (action v) z := by
  rw [tilt,Replica.Positive.overlap_double,Laplace.exp_apply,← Real.exp_add,action,
    ContinuousMap.sum_apply,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : re (z.2 i) * re (z.2 i) + im (z.2 i) * im (z.2 i) = 1 := by
    rw [re,im,← Complex.normSq_apply,← Complex.sq_norm,Circle.norm_coe,one_pow]
  rw [Replica.Positive.profile,real_mul,ContinuousMap.smul_apply,smul_eq_mul]
  by_cases hi : 0 ≤ v i
  · rw [ite_eq_left hi,abs_of_nonneg hi]
    simp only [mark,ite_true,ContinuousMap.coe_mk,Function.comp_apply,Endpoint.Fold.word,
      List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,first,Pi.one_apply,one_mul,mul_one]
    linear_combination (-2 * v i) * h
  · rw [ite_eq_right hi,abs_of_neg (not_le.mp hi)]
    simp only [mark,Bool.false_eq_true,ite_false,ContinuousMap.coe_mk,Function.comp_apply,
      Endpoint.Fold.word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,second,
      Pi.one_apply,one_mul,mul_one]
    linear_combination (2 * v i) * h

variable [Fintype E] (g : Graph I E) (p : XY.Charge I) (L : List I)

def reading (P : Test I) (hP : Smooth P) : C(Sample I,ℝ) →L[ℝ] ℝ :=
  ReflectionKernel.functional (law I) ⟨_,continuous_scan g hP.1 1 p L⟩ (ContinuousMap.id _)

theorem angle_eq (v : I → ℝ) (P : Test I) (hP : Smooth P) :
    angle g v p L P =
      Real.exp (-(∑ i, 2 * |v i|)) * reading g p L P hP (NormedSpace.exp (action v)) := by
  change _ = _ * ∫ z, insert g 1 0 p L z.1 (first 1 z) (second 1 z) * P z.1 (second 1 z) *
    NormedSpace.exp (action v) z ∂law I
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [shift,mul_left_comm]

theorem reading_positive (P : Test I) (hP : Smooth P) (X Y : List I) :
    reading g p L P hP (mark true X * mark true Y) = scan g P 1 p (Y ++ (L ++ X)) := by
  refine integral_congr_ae (.of_forall fun z => ?_)
  change insert g 1 0 p L z.1 (first 1 z) (second 1 z) * P z.1 (second 1 z) *
    (Endpoint.Fold.word (first 1 z) X * Endpoint.Fold.word (first 1 z) Y) = _
  simp only [Endpoint.Fold.Step.insert,Endpoint.Fold.word,List.map_append,List.prod_append]
  ring

theorem reading_signed (w : I → ℝ) (K ε : ℝ)
    (h : Smooth (fun u y => K + ε * probe w u y)) (X Y : List I) :
    reading g p L (fun u y => K + ε * probe w u y) h (mark true X * mark false Y) =
      scan g (reward w K ε (L ++ X)) 1 p Y := by
  rw [scan_swap,show loss w 1 = 0 by simp [loss],mul_zero,mul_zero,sub_zero]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change insert g 1 0 p L z.1 (first 1 z) (second 1 z) * (K + ε * probe w z.1 (second 1 z)) *
    (Endpoint.Fold.word (first 1 z) X * Endpoint.Fold.word (second 1 z) Y) = _
  simp only [Endpoint.Fold.Step.insert,reward,Endpoint.Fold.word,List.map_append,List.prod_append]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Tilt
end
