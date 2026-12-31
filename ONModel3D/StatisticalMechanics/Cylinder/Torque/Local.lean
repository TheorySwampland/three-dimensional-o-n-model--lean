module

public import ONModel3D.StatisticalMechanics.Cylinder.Torque.Form
public import ONModel3D.StatisticalMechanics.Cylinder.Parts.Definition
import Mathlib.Tactic

/-! The local rotation and its exact cancellation after translating each offset
back to the origin of its averaging cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Torque

open Finset MeasureTheory PhaseDiagram
open Typical (cube)
open Blocks (mark)
open Conditional (Bound)

variable {N : ℕ+} {X : Type} [AddCommGroup X]

def average (p : Site →+ X) (n : ℕ) (i : X) (c : Fin N) (σ : X → Spin N) : ℝ :=
  ((cube n).card : ℝ)⁻¹ * ∑ v ∈ cube n, (σ (i + p v)).val c

def arrow (p : Site →+ X) (n : ℕ) (u : Site) (c : Fin N) (i : X) (σ : X → Spin N) :=
  2 * ((σ i).val 0 * average p n (i - p u) c σ -
    (σ i).val c * average p n (i - p u) 0 σ)

theorem continuous_average (p : Site →+ X) (n : ℕ) (i : X) (c : Fin N) :
    Continuous (average p n i c) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => by fun_prop)

theorem continuous_arrow (p : Site →+ X) (n : ℕ) (u : Site) (c : Fin N) (i : X) :
    Continuous (arrow p n u c i) := by
  unfold arrow
  have ha := continuous_average p n (i - p u) c
  have hb := continuous_average p n (i - p u) (0 : Fin N)
  fun_prop

theorem cancel (p : Site →+ X) (n : ℕ) (c : Fin N) (i : X) (σ : X → Spin N) :
    ∑ u ∈ cube n, arrow p n u c (i + p u) σ = 0 := by
  simp only [arrow, add_sub_cancel_right, ← mul_sum, sum_sub_distrib, ← sum_mul]
  unfold average
  ring

variable [Fintype X]

def error (p : Site →+ X) (n : ℕ) (u : Site) (c : Fin N) (i : X) (σ : X → Spin N) :=
  arrow p n u c i σ - mark c i σ

theorem continuous_error (p : Site →+ X) (n : ℕ) (u : Site) (c : Fin N) (i : X) :
    Continuous (error p n u c i) :=
  (continuous_arrow p n u c i).sub (Blocks.continuous_mark c i)

variable [DecidableEq X]

theorem source (p : Site →+ X) (n : ℕ) (c : Fin N) (i : X) (σ : X → Spin N) :
    Conditional.Form.G (matrix p n) 0 c i σ =
      (∑ u ∈ cube n, arrow p n u c i σ) / (cube n).card := by
  simp only [Conditional.Form.G, Pi.zero_apply, zero_mul, sub_zero, mul_assoc, ← mul_sum]
  rw [apply_matrix p n i (fun j => Blocks.bond Sign.axis c i j σ)]
  simp only [Blocks.bond, Sign.axis, arrow, average, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

theorem torque_eq (p : Site →+ X) (n : ℕ) (c : Fin N) (B : Finset X) :
    Parts.torque (matrix p n) 0 c B = fun σ =>
      (∑ u ∈ cube n, ∑ i ∈ B, arrow p n u c i σ) / (cube n).card := by
  funext σ
  simp only [Parts.torque, source, ← sum_div]
  rw [sum_comm]

theorem torque_shift (p : Site →+ X) (n : ℕ) (c : Fin N) (B : Finset X) :
    Parts.torque (matrix p n) 0 c B = fun σ =>
      (∑ u ∈ cube n, ((∑ i ∈ B, arrow p n u c i σ) -
        (∑ i ∈ B, arrow p n u c (i + p u) σ))) / (cube n).card := by
  rw [torque_eq]
  funext σ
  simp only [sum_sub_distrib]
  rw [sum_comm (f := fun u i => arrow p n u c (i + p u) σ)]
  simp only [cancel, sum_const_zero, sub_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Torque
end
