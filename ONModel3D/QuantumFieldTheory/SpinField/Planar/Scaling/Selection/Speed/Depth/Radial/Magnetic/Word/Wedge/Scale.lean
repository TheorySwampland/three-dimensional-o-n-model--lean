module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Depth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Measure the two-copy error in units of the actual one-arm law. Uniform inverse prices only enter terms containing an adjustable transfer tolerance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Filter Real Expense TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (thickness)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open TreeJet.Elevation (height)
open scoped Classical Topology

variable {ν : State} {L r d j m k n : ℕ} {p : Site}
    {M N W α C η σ ε b θ τ : ℝ}

def unit (ν : State) (L d : ℕ) := leg ν (d*width L) / leg ν L

theorem unit_pos (a : Growth ν α C) (L d : ℕ) : 0 < unit ν L d :=
  div_pos (leg_pos a.free _) (leg_pos a.free _)

theorem unit_compare (a : Growth ν α C) (hr : 0 < r)
    (hd : 16*r ≤ d) (hs : (d:ℝ) ≤ exp (2*θ*j)*r) (L : ℕ) :
    unit ν L r ≤ C * exp (2*θ*j) * unit ν L d := by
  rw [unit,unit,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (leg_pos a.free _).le
  refine Expense.compare a (Nat.mul_pos hr (width_pos L))
    (Nat.mul_le_mul_right _ (by omega : r ≤ d)) ?_
  rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)

theorem unit_height (a : Growth ν α C) (h : Position m j d p) (L : ℕ) :
    leg ν (height L d) / leg ν L ≤ C*32*unit ν L d := by
  obtain ⟨h₁,h₂,h₃⟩ := Price.drop (L := L) h
  rw [unit,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Expense.compare a h₁ h₂ (by exact_mod_cast h₃))
    (leg_pos a.free _).le

theorem unit_floor (a : Growth ν α C) (h : Position m j d p) (hL : 1 ≤ L) :
    1 ≤ C*(3*width m)*exp (log (width m)*j)*unit ν L d := by
  have h₁ : L ≤ d*width L :=
    (show L ≤ width L by unfold width; omega).trans
      (Nat.le_mul_of_pos_left _ (by have := h.room.minimum; omega))
  have h₂ : d*width L ≤ 3*width m*width m^j*L := by
    rw [mul_assoc 3, mul_comm 3, mul_assoc]
    exact Nat.mul_le_mul h.upper (by unfold width; omega)
  have h₃ := width_pos m
  rw [unit,← mul_div_assoc,one_le_div (leg_pos a.free _),mul_assoc C]
  refine Expense.compare a hL h₁ ?_
  rw [mul_comm (log _),exp_natCast_mul,exp_log (Nat.cast_pos.mpr h₃)]
  exact_mod_cast h₂

theorem tolerance_bound (a : Growth ν α C) (h : Position m j d p) (hL : 1 ≤ L)
    (k : ℕ) (hη : η ≤ exp (-(24+2*log (width m))*j)) :
    128*((k:ℝ)+1)*η*exp (10*j)^2 ≤
      (128*((k:ℝ)+1)*(C*(3*width m))^2)*exp (-4*j)*unit ν L d^2 := by
  have h₀ := a.constant_pos
  have hu := unit_floor a h hL
  have hx := pow_le_pow_left₀ zero_le_one hu 2
  rw [one_pow] at hx
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη
    (show 0 ≤ 128*((k:ℝ)+1) by positivity)) (sq_nonneg _)).trans ?_
  refine (le_mul_of_one_le_right (by positivity : 0 ≤ 128*((k:ℝ)+1)*
    exp (-(24+2*log (width m))*j)*exp (10*j)^2) hx).trans_eq ?_
  rw [mul_pow,mul_pow]
  have he : exp (-(24+2*log (width m))*j)*exp (10*j)^2*exp (log (width m)*j)^2 =
      exp (-4*j) := by
    rw [← exp_natCast_mul,← exp_natCast_mul,← exp_add,← exp_add]
    congr 1
    push_cast
    ring
  rw [← he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
