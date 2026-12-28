module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Threshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! At criticality the peaks of susceptibility divided by radius
have bounded ratios. The comparison is uniform in the outer box. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter
open NonGaussian NonGaussian.Bridge
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Thermal.Length Thermal.Length.Weak
open Plan.Scale

variable {ν : State} {α C : ℝ} {s d : ℕ}

theorem radius_bound (ht : Current.BoundedTwist) {L : ℕ} (hL : 1 ≤ L) :
    ∃ A > (0:ℝ), ∀ s d : ℕ, 1 ≤ s → s ≤ d →
      Weak.quotient betaChi d ≤ scaleCost L * Weak.quotient betaChi s → (d:ℝ)/s ≤ A := by
  obtain ⟨η,hη,c,hc,_,_,hg⟩ := Thermal.Length.Remote.growth ht
  have hsf := scaleCost_pos hL
  refine ⟨(scaleCost L / c)^2, by positivity, ?_⟩
  intro s d hs hd hq
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (hs.trans hd)
  have hr := div_pos hd' hs'
  have h1 : (1:ℝ) ≤ d / (s:ℝ) := (one_le_div hs').mpr (Nat.cast_le.mpr hd)
  have hX : 0 < X betaChi s := positive ⟨betaChi_pos,le_rfl⟩ s
  have h₁ := (hg betaChi ⟨half_le_self betaChi_pos.le,le_rfl⟩ s d hs hd
    (by rw [Thermal.m_betaChi, mul_zero]; exact zero_le_one)).1
  have h₂ : c * Real.sqrt ((d:ℝ)/s) ≤ scaleCost L := by
    apply le_of_mul_le_mul_right _ hX
    apply le_of_mul_le_mul_right _ hr
    calc
      _ = c * (((d:ℝ)/s)^((1:ℝ)/2) * ((d:ℝ)/s)^((1:ℝ))) * X betaChi s := by
        rw [Real.sqrt_eq_rpow, Real.rpow_one]
        ring
      _ ≤ X betaChi d := by
        rw [← Real.rpow_add hr]
        refine le_trans ?_ h₁
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) hc.le) hX.le
      _ ≤ scaleCost L * X betaChi s * ((d:ℝ)/s) := by
        rw [Weak.quotient,Weak.quotient,div_le_iff₀ hd'] at hq
        exact hq.trans_eq (by ring)
  refine (Real.sq_sqrt hr.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ _)
  exact (le_div_iff₀ hc).mpr ((mul_comm _ _).trans_le h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double
end
