module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.White
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Mixed and white terms need a square-sum estimate only at the current extent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Row

open Scaling.Equator.Window.Ramp Scaling.Equator.Window.Ramp.Budget
open Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Row
open Finset
open NonGaussian.Threshold (axial)
open Trial.Magnetic (Tag)
open Thermal.Dose (pair)

variable {ν : Scale.State} {K X Z : ℝ} {d : ℕ} {V : Finset Site}
    {D : Finset White.Tag} {b : ↥D → Tag}

theorem SquareAt.average_sum (h : SquareAt ν K d) (hK : 0 ≤ K)
    (hc : V.card ≤ d^3) (j : Tag) :
    (∑ y ∈ V, average ν j y ^ 2) ≤ j.2.2^2 * (K * (d:ℝ)^3 * axial ν d ^ 2) := by
  have hs : (∑ y ∈ V, (∑ x ∈ j.2.1, pair ν x y)^2) ≤
      (j.2.1.card:ℝ) * ((j.2.1.card:ℝ) * (K * (d:ℝ)^3 * axial ν d ^ 2)) := by
    refine (sum_le_sum (s := V) (fun y _ => sq_sum_le_card_mul_sum_sq
      (s := j.2.1) (f := fun x => pair ν x y))).trans ?_
    rw [← mul_sum,sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := j.2.1) fun x _ => h V hc x
  simp only [average,mul_pow,← mul_sum,div_pow,sq_abs]
  rcases eq_or_ne (j.2.1.card:ℝ) 0 with hz|hz
  · rw [hz,zero_pow (by decide : 2 ≠ 0),div_zero,zero_mul]
    positivity
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
  field_simp


namespace SquareAt

variable (hk : SquareAt ν K d) (h : Table d V D X Z b)
include hk h

theorem cross (hK : 0 ≤ K) (j : Tag) :
    (∑ e : ↥D, B ν j (b e) ^ 2) ≤
      K * (Z/X * (d:ℝ)^3 * axial ν d) * (j.2.2^2 * axial ν d) := by
  simp only [h.entry]
  refine (h.sum_le (fun x => average ν j x ^ 2) (fun _ => sq_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_left (hk.average_sum hK h.volume j) h.nonneg).trans_eq
    (by ring)

theorem mixed (hK : 0 ≤ K) (A : Finset Tag) :
    (∑ j ∈ A, ∑ e : ↥D, B ν j (b e) ^ 2) ≤
      K * (Z/X * (d:ℝ)^3 * axial ν d) * ∑ j ∈ A, j.2.2^2 * axial ν d := by
  rw [mul_sum]
  exact sum_le_sum fun j _ => hk.cross h hK j

theorem block (hK : 0 ≤ K) :
    (∑ e : ↥D, ∑ f : ↥D, B ν (b e) (b f) ^ 2) ≤
      K * (Z/X * (d:ℝ)^3 * axial ν d)^2 := by
  refine (sum_le_sum fun e _ => hk.cross h hK (b e)).trans ?_
  rw [← mul_sum,← sum_mul]
  have hp := h.nonneg
  have hh := mul_le_mul_of_nonneg_left h.total
    (by positivity : 0 ≤ K * (Z/X * (d:ℝ)^3) * axial ν d^2)
  exact le_trans (le_of_eq (by ring)) (hh.trans_eq (by ring))

end SquareAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Row
