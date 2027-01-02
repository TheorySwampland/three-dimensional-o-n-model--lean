module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Factor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The imaginary modular rotation has half the angular speed in
fractional coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}
open QFTInfra.CFT (axis)
variable {i : Fin 3} {u : Point 2}
variable {σ R b : ℝ}

def half (t : ℝ) : ℝ := sin t/(1+cos t)

theorem half_zero : half 0 = 0 := by simp [half]

theorem half_deriv : HasDerivAt half (1/2) 0 := by
  have ht := (hasDerivAt_sin 0).div ((hasDerivAt_cos 0).const_add 1)
    (by norm_num : (1:ℝ)+cos 0 ≠ 0)
  norm_num [half] at ht ⊢
  exact ht

theorem half_angles (ht : 0 < 1+cos t) :
    cos t = (1-half t^2)/(1+half t^2) ∧ sin t = 2*half t/(1+half t^2) := by
  have hh : (1+cos t)^2 + sin t^2 = 2*(1+cos t) := by
    linarith only [sin_sq_add_cos_sq t]
  have he : 1 + half t^2 = 2/(1+cos t) := by
    rw [half]
    field_simp
    linarith only [hh]
  rw [he]
  unfold half
  constructor
  · field_simp
    linarith only [sin_sq_add_cos_sq t]
  field_simp

theorem time_cell (ht : 0 < 1+cos t) (z : Coord) : time t z = cell 0 (-1) (half t) z := by
  obtain ⟨hc,hs⟩ := half_angles ht
  have hp : 0 < 1+half t^2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  refine Coord.ext ?_ ?_ ?_
  · simp only [time,cell,hc,hs,neg_one_mul,sub_neg_eq_add]
    field_simp
    ring
  · simp only [time,cell,hc,hs,neg_one_mul,sub_neg_eq_add]
    field_simp
    ring
  ext i
  fin_cases i <;> simp [time,cell,hc,hs,component]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
