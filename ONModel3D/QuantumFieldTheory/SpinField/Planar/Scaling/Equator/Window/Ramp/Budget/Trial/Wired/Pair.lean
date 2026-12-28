module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! # The second wired harmonic at the critical temperature

The estimate holds uniformly over the centers and both lattice radii.
Relative to the square of the first harmonic it gains a strict power
of the ratio of the inner and outer radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair

open StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Plan.Scale
open Relay (tau SecondRate)

variable {ν : State} {α C : ℝ}

theorem uniform (h : Growth ν α C) :
    ∃ H : ℝ, 0 < H ∧ ∀ (o : Site) (s d : ℕ), 1 ≤ s → s ≤ d → SecondRate ν o s d H := by
  obtain ⟨K,hK,hp⟩ := Port.uniform h Current.bounded_twist
  exact of_port h hK hp

theorem free (hν : IsFreeBoundaryState betaChi ν) :
    ∃ H : ℝ, 0 < H ∧ ∀ (o : Site) (s d : ℕ), 1 ≤ s → s ≤ d → SecondRate ν o s d H := by
  obtain ⟨α,C,h⟩ := growth_of_contact hν Current.bounded_twist (Current.Twist.contact_bounds hν)
  exact uniform h

theorem gain (h : Growth ν α C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (o : Site) (s d : ℕ), 1 ≤ s → s ≤ d →
      tau (move o (box s)) (move o (box d)) 2 /
        (tau (move o (box s)) (move o (box d)) 1)^2 ≤ B * ((s:ℝ)/d)^α := by
  obtain ⟨H,hH,hr⟩ := uniform h
  have hc := h.constant_pos
  refine ⟨H*C*(16384*C^2)^2,by positivity,fun o s d hs hd => ?_⟩
  have hp := pow_pos (first_pos h o hs hd) 2
  have hi : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hj : 0 < (d:ℝ) := Nat.cast_pos.mpr (hs.trans hd)
  have hk := Real.rpow_pos_of_pos (div_pos hj hi) α
  rw [show (s:ℝ)/d = ((d:ℝ)/s)⁻¹ by rw [inv_div],
    Real.inv_rpow (div_pos hj hi).le,← div_eq_mul_inv,div_le_div_iff₀ hp hk,mul_comm]
  exact gain_of_rate h hH o hs hd (hr o s d hs hd)

theorem power :
    ∃ α B : ℝ, 0 < α ∧ 0 < B ∧ ∀ (o : Site) (s d : ℕ), 1 ≤ s → s ≤ d →
      tau (move o (box s)) (move o (box d)) 2 /
        (tau (move o (box s)) (move o (box d)) 1)^2 ≤ B * ((s:ℝ)/d)^α := by
  obtain ⟨α,C,h⟩ := growth_of_contact free_at_chi Current.bounded_twist
    (Current.Twist.contact_bounds free_at_chi)
  obtain ⟨B,hB,hg⟩ := gain h
  exact ⟨α,B,h.pos,hB,hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair
