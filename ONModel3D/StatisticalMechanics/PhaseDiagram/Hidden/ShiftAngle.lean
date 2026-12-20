module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.AngleLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Gram
import Mathlib.MeasureTheory.Group.Integral

/-! A common rotation of all interior and exterior phases leaves every
bond unchanged. Pull the rotation through the conditional angle integral,
then use inversion symmetry for the imaginary component at alignment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical
open Activation (Record pr)
open Charge (joinSpin coord discRadius)
open Amplitude (regenerate circleLaw alignedExterior inside updateSample integral_circleLaw)

variable {N : ℕ+} {i j : Fin N} {D : Finset Site} {x : Site}

def exterior (hij : i ≠ j) (U : Record i j) (a : Circle) : SpinConfiguration N :=
  fun x => joinSpin hij (U x, a)

theorem pr_exterior (hij : i ≠ j) (U : Record i j) (a : Circle) :
    pr i j (exterior hij U a) = U :=
  funext fun _ => Charge.spinProj_joinSpin _ _ _

theorem first_exterior (hij : i ≠ j) (U : Record i j) (a : Circle) (x : Site) :
    (exterior hij U a x).val i = discRadius (U x) * (a : ℂ).re :=
  Amplitude.first_join hij _ _

theorem second_exterior (hij : i ≠ j) (U : Record i j) (a : Circle) (x : Site) :
    (exterior hij U a x).val j = discRadius (U x) * (a : ℂ).im :=
  Amplitude.second_join hij _ _

private theorem shift_weight (D : Finset Site) (K : ↥(incidentBonds D) → ℝ)
    (a : Circle) (z : ↥D → Circle) :
    XY.angleWeight (XY.bondCharge D) K (XY.bondPhase D (fun _ => XY.point.symm a))
      ((fun _ => a) * z) = XY.angleWeight (XY.bondCharge D) K 1 z := by
  have he (y : Site) :
      XY.inside D y ((fun _ => a) * z) * XY.outside D (fun _ => XY.point.symm a) y =
        a * XY.inside D y z := by
    by_cases hy : y ∈ D
    · simp only [XY.inside, XY.outside, dite_eq_left hy, ite_eq_left hy, mul_one]
      rfl
    · simp [XY.inside, XY.outside, hy]
  unfold XY.angleWeight
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  change K e * XY.re (XY.inside D e.val.1 ((fun _ => a) * z) /
    XY.inside D (target e.val) ((fun _ => a) * z) *
      (XY.outside D (fun _ => XY.point.symm a) e.val.1 /
        XY.outside D (fun _ => XY.point.symm a) (target e.val))) =
    K e * XY.re (XY.inside D e.val.1 z / XY.inside D (target e.val) z * 1)
  rw [← mul_div_mul_comm, he, he, mul_div_mul_comm]
  simp

theorem integral_circleLaw_exterior (hij : i ≠ j) (β : ℝ) (D : Finset Site)
    (U : Record i j) (a : Circle) (F : (↥D → Circle) → ℝ) :
    (∫ z, F z ∂(circleLaw hij β (exterior hij U a) (inside D U)).toMeasure) =
      ∫ z, F ((fun _ => a) * z)
        ∂(circleLaw hij β (alignedExterior hij U) (inside D U)).toMeasure := by
  have hout (y : Site) (_ : y ∉ D) :
      exterior hij U a y = joinSpin hij (U y, XY.point (XY.point.symm a)) := by
    rw [Homeomorph.apply_symm_apply]
    rfl
  rw [Length.integral_circleLaw_of_exterior hij β D U _ (fun _ => XY.point.symm a) hout,
    Length.integral_circleLaw_aligned, XY.angleAverage, XY.angleAverage, XY.partition, XY.partition]
  have h (G : (↥D → Circle) → ℝ) := integral_mul_left_eq_self (μ := XY.product (↥D)) G
    (fun _ => a)
  conv_lhs =>
    arg 1
    rw [← h]
  conv_lhs =>
    arg 2
    rw [← h]
  simp only [shift_weight]

theorem regenerate_exterior (hij : i ≠ j) (β : ℝ) (U : Record i j) (a : Circle)
    (hx : x ∈ D) (F : ℂ → ℝ) :
    regenerate hij β D U (exterior hij U a) (fun σ => F (coord i j (σ x))) =
      regenerate hij β D U (alignedExterior hij U) (fun σ => F ((a : ℂ) * coord i j (σ x))) := by
  rw [regenerate, regenerate, ← integral_circleLaw, ← integral_circleLaw,
    integral_circleLaw_exterior]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have he (τ : SpinConfiguration N) (w : ↥D → Circle) :
      updateSample hij τ (inside D U) w x = joinSpin hij (U x, w ⟨x,hx⟩) :=
    dite_eq_left hx
  dsimp only
  rw [he, he, Charge.coord_joinSpin, Charge.coord_joinSpin, Pi.mul_apply, Circle.coe_mul,
    mul_left_comm (a : ℂ)]

theorem integral_circleLaw_aligned_im (hij : i ≠ j) (β : ℝ) (D : Finset Site)
    (U : Record i j) (p : XY.Charge ↥D) :
    (∫ z, XY.im (p z) ∂(circleLaw hij β (alignedExterior hij U) (inside D U)).toMeasure) = 0 := by
  rw [Length.integral_circleLaw_aligned, XY.angleAverage, XY.imaginary_zero, zero_div]

theorem regenerate_aligned_im (hij : i ≠ j) (β : ℝ) (U : Record i j) (hx : x ∈ D) :
    regenerate hij β D U (alignedExterior hij U) (fun σ => (coord i j (σ x)).im) = 0 := by
  rw [regenerate, ← integral_circleLaw]
  have he (z : ↥D → Circle) :
      (coord i j (updateSample hij (alignedExterior hij U) (inside D U) z x)).im =
        discRadius (U x) * XY.im (XY.evaluation (⟨x,hx⟩ : ↥D) z) := by
    have h : updateSample hij (alignedExterior hij U) (inside D U) z x =
        joinSpin hij (U x, z ⟨x,hx⟩) := dite_eq_left hx
    rw [h, Charge.coord_joinSpin, Complex.im_ofReal_mul]
    rfl
  simp only [he, integral_const_mul, integral_circleLaw_aligned_im, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
end
