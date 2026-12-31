module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Motion.Special
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The special map fixing the origin can send any nonzero point to
the unit axis, where the physical wall pairing determines the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance

open Filter MeasureTheory Set
open QFTInfra.Foundation (Point Config)
open Critical NonGaussian
open Stress.Fixed (Observable)
variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {X : ℕ → Observable} (A : Table u ν t X) (hx : Scalar u t X)

open Insertion (axisPoint)
open UniqueCFT (sqLength specialMap specialDenom)
open Peak.Wall (terminal)
open Cloud (pole pole_unit)

variable (ht : Tendsto t u atTop) (hfree : IsFreeBoundaryState betaChi ν)
    {U d : ℝ} (hU : AxialLaw u ν (terminal ∘ t) X U)
    (hK : Cloud.SpecialWard A ![none,none] d)

include ht hfree hx hU hK

theorem vacuum_origin {x : Point 2} (h : x ≠ 0) :
    A.H 2 ![none,none] ![0,x] = vacuum U x := by
  let b := UniqueCFT.Kelvin.inv x - pole
  have hb : UniqueCFT.Kelvin.inv x - b = pole := sub_sub_cancel ..
  have hs : specialDenom b x = sqLength x := by
    rw [← Reflect.denominator h,hb,pole_unit,one_mul]
  have hd : specialDenom b 0 = 1 := by simp [specialDenom,sqLength]
  have he : specialMap b ∘ (![0,x] : Config 2 2) = ![0,axisPoint (1/2)] := by
    funext i
    fin_cases i
    · simp [specialMap,sqLength]
    · change specialMap b x = axisPoint (1/2)
      rw [Reflect.transform h,hb,UniqueCFT.Kelvin.inv,UniqueCFT.radius_sq,pole_unit,inv_one,one_smul]
      norm_num [pole,QFTInfra.CFT.axis,axisPoint]
  have hi : Function.Injective (![0,x] : Config 2 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h,h.symm]
  have hp (i : Fin 2) : 0 < (specialDenom b ((![0,x] : Config 2 2) i))⁻¹ := by
    fin_cases i
    · simp [hd]
    · change 0 < (specialDenom b x)⁻¹
      simpa only [hs] using inv_pos.mpr (UniqueCFT.sqLength_pos h)
  have hv := Cloud.acts_special A ht hfree hx ![none,none] d hK b hi hp
  rw [hv,he,A.axis ht hU (by norm_num : (0:ℝ) < 1/2),vacuum,vacuum,
    Insertion.axis_radius (by norm_num)]
  have hr : QFTInfra.Foundation.radius x ^ 2 = sqLength x := UniqueCFT.radius_sq _
  simp only [Cloud.scales,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Cloud.dimension,hd,hs,← hr,Real.rpow_ofNat]
  ring

theorem vacuum_pair {x y : Point 2} (h : x ≠ y) :
    A.H 2 ![none,none] ![x,y] = vacuum U (y-x) := by
  have hi : Function.Injective (![x,y] : Config 2 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h,h.symm]
  have he : (fun i => -x + (![x,y] : Config 2 2) i) = ![0,y-x] := by
    funext i
    fin_cases i <;> simp [sub_eq_add_neg,add_comm]
  rw [← A.translate ht hfree hx _ hi (-x),he,vacuum_origin A hx ht hfree hU hK
    (sub_ne_zero.mpr h.symm)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
