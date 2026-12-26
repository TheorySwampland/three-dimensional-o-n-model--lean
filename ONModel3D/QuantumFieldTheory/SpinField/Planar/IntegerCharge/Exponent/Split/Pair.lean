module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Outer
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
import Mathlib.Tactic.Linarith

/-! Uniform two-point comparison for the two scales in the split-leg
estimate. The lower bound includes the full enlarged box, while the
upper bound applies to all displacements beyond the dyadic radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split

open NonGaussian Scaling Scaling.Collision QFTInfra.Foundation
open Critical (pointDecayConstant pointDecayConstant_pos)
open Threshold (axial axial_upper twoPoint_le_axial_of_norm)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

theorem pair (h : Magnetic ν S z μ Δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j : ℕ,
      c * mass ν j ≤ axial ν (2 ^ j) ∧ axial ν (2 ^ j) ≤ C * mass ν j ∧
      (∀ x : Site, ‖x‖ ≤ 128 * (2 : ℝ) ^ j → c * mass ν j ≤ twoPoint ν x) ∧
      (∀ x : Site, (2 : ℝ) ^ j ≤ ‖x‖ → twoPoint ν x ≤ C * mass ν j) := by
  obtain ⟨D,hD,hd⟩ := h.ordinary (p := 5 / 4) (by norm_num) (by linarith only [h.small])
  obtain ⟨K,hK,hk⟩ := Fusion.Estimate.Triple.magnetic_lower h.free hD 128
  refine ⟨K⁻¹,pointDecayConstant,inv_pos.mpr hK,pointDecayConstant_pos,fun j => ?_⟩
  have hl (x : Site) (hx : ‖x‖ ≤ 128 * (2 : ℝ) ^ j) : K⁻¹ * mass ν j ≤ twoPoint ν x := by
    apply (inv_mul_le_iff₀ hK).mpr
    apply hk j (hd j) x
    rw [Critical.mem_box_norm,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_two]
    exact hx
  have hu : axial ν (2 ^ j) ≤ pointDecayConstant * mass ν j := by
    have ha := axial_upper h.free (by positivity : 0 < (2 : ℕ) ^ j)
    rw [mul_div_assoc] at ha
    exact ha
  refine ⟨hl (Pi.single 0 (↑(2 ^ j : ℕ) : ℤ)) ?_,hu,hl,fun x hx =>
    (twoPoint_le_axial_of_norm h.free (by simpa only [Nat.cast_pow,Nat.cast_two] using hx)).trans hu⟩
  rw [Pi.norm_single,Int.norm_natCast,Nat.cast_pow,Nat.cast_two]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split
