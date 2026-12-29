module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Calibrated.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import Mathlib.Tactic.Linarith

/-! An exact thermal axial power determines the full real covariance.
The original dot-product unit puts one half of its kernel in each
real component. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open Collision (powerKernel)
open Equator.Rigid (line components Calibrated)
open FirstZero.Ball (RealWord)

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C Δ : ℝ}

theorem calibrated (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (hQ : Q ∈ family S)
    (_hlo : 1/2 < Δ) (_hhi : Δ < 3/4) (hp : ∀ r > (0:ℝ), profile Q r = r ^ (-2*Δ)) :
    Calibrated Q Δ := by
  have hline : line Q 1 = 1/2 := by
    have he := component Q zero_lt_one
    rw [hp 1 one_pos, Real.one_rpow] at he
    linarith only [he]
  have hrep := represents_power hS hg hη hc hC hQ hp
  obtain ⟨β,a,z,h⟩ := hQ
  intro i j f g
  let d := (Real.sqrt (line Q 1))⁻¹
  let F := fun x : Point 2 × Point 2 => powerKernel Δ x.1 x.2 * f x.1 * g x.2
  obtain ⟨hi,hf⟩ := hrep f g
  have hw : windowPair Q 0 f g = (1/2:ℝ) * ∫ x, F x := by
    rw [Collision.pair] at hf
    change 2 * windowPair Q 0 f g = ∫ x, F x at hf
    linarith only [hf]
  have hunit : d ^ 2 * (1/2:ℝ) = 1 := by
    dsimp only [d]
    rw [hline, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  have hm : RealWord (Q.map fun ω => d • ω) ![i,j] ![f,g] =
      d ^ 2 * (if i = j then windowPair Q 0 f g else 0) := by
    rw [RealWord, mixedMoment_map_smul]
    change d ^ 2 * RealWord Q ![i,j] ![f,g] = _
    rw [components (h.orthogonal hS)]
    simp only [RealWord, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, windowPair]
    rfl
  rw [hw] at hm
  simp only [RealWord, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hm
  refine ⟨?_,?_,?_⟩
  · by_cases hij : i = j
    · simpa only [ite_eq_left hij, powerKernel] using hi
    simp [hij]
  · let X := ![componentTest (N := 2) i f, componentTest (N := 2) j g]
    simpa only [X, d, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using!
      integrable_map_smul Q d X (h.field.2 2 X).1
  · by_cases hij : i = j
    · rw [ite_eq_left hij, ← mul_assoc, hunit, one_mul] at hm
      simpa only [d, F, ite_eq_left hij, powerKernel] using! hm
    simpa only [d, ite_eq_right hij, integral_zero, mul_zero] using! hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
