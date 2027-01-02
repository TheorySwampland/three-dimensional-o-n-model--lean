module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At a fixed pair of sites the numerator and second unit cancel. Change the first reference at the same site, with the same color and sampled letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio

open WordJet PowerSeries
open Real (exp)
open scoped Classical

variable {X Y U V P Q r r' : Direction} {k : ℕ} {A B H δ : ℝ}

theorem read_change (h : constantCoeff r' ≠ 0)
    {I : Type} (mark : Fin 2 → I → ℝ) (i : Fin 2) (a : I) :
    (r*r'⁻¹)*Exchange.Lift.read mark r' i a = Exchange.Lift.read mark r i a := by
  rw [Exchange.Lift.read,Exchange.Lift.read,mul_left_comm,mul_assoc,
    PowerSeries.inv_mul_cancel _ h,mul_one]

theorem point_change (h : constantCoeff r' ≠ 0) {I J : Type}
    (mark : Fin 2 → I → ℝ) (i : Fin 2) (z : J) :
    (r*r'⁻¹) • (fun a : J → I => Exchange.Lift.read mark r' i (a z)) =
      fun a => Exchange.Lift.read mark r i (a z) := by
  funext a
  exact read_change h mark i (a z)

theorem cancel (h : constantCoeff r' ≠ 0) (P Q : Direction) :
    P * (r*Q) = (r*r'⁻¹) * (P*(r'*Q)) := by
  calc
    _ = P*(r*Q)*(r'⁻¹*r') := by rw [PowerSeries.inv_mul_cancel _ h,mul_one]
    _ = _ := by ring

theorem normalized (hy : constantCoeff Y ≠ 0) :
    Y⁻¹ = C (constantCoeff Y)⁻¹ * (C (constantCoeff Y)⁻¹ * Y)⁻¹ := by
  let c := C (constantCoeff Y)⁻¹
  have h : constantCoeff (c*Y) ≠ 0 := by
    rw [map_mul,constantCoeff_C]
    exact mul_ne_zero (inv_ne_zero hy) hy
  calc
    _ = ((c*Y)⁻¹ * (c*Y)) * Y⁻¹ := by rw [PowerSeries.inv_mul_cancel _ h,one_mul]
    _ = c * (c*Y)⁻¹ * (Y*Y⁻¹) := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel _ hy,mul_one]

theorem inverse_bound (hy : constantCoeff Y ≠ 0)
    (hc : |(constantCoeff Y)⁻¹| ≤ B) (hY : testNorm k 1 Y ≤ B) :
    testNorm k 1 Y⁻¹ ≤ B * (((k:ℝ)+1)*(1+B*B)^k) := by
  have hu : constantCoeff (C (constantCoeff Y)⁻¹ * Y) = 1 := by
    rw [map_mul,constantCoeff_C,inv_mul_cancel₀ hy]
  have hp := (abs_nonneg _).trans hc
  rw [normalized hy,test_scale]
  refine mul_le_mul hc ((Screen.inverse_bound hu k).trans ?_) (apply_nonneg ..) hp
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg zero_le_one (apply_nonneg ..)) (add_le_add le_rfl ?_) _) (by positivity)
  rw [test_scale]
  exact mul_le_mul hc hY (apply_nonneg ..) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio
end
