module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Geometric
import Mathlib.Tactic.Linarith

/-! # The signed radial charge on a translated window

Moving the two radii successively leaves two nonnegative work terms.
This controls the free slope directly from the diagonal bound, before
any estimate on the short arms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open Window.Pulse

variable {V W : ℕ → ℝ → ℝ → ℝ} {G : ℕ → ℝ → ℝ}

theorem radial_charge (h : Potential.Variation V G W)
    (hw : ∀ j x y, 0 ≤ W j x y) (j : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    π * (∫ s in x..y, G j s) ≤ V j y y - V j x x := by
  have step (a : ℝ) :
      V j x a + π / 2 * (∫ s in x..y, G j s) ≤ V j y a := by
    have he := h.change j x (y-x) (a-x)
    rw [add_sub_cancel, add_sub_cancel, intervalIntegral.integral_comp_add_left,
      add_zero, add_sub_cancel] at he
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg pi_pos.le
      (intervalIntegral.integral_nonneg (sub_nonneg.mpr hxy) fun _ _ => hw _ _ _))
  have hx := step x
  rw [h.symm j y x] at hx
  linarith only [hx, step y]

theorem charge_band (h : Potential.Variation V G W)
    (hw : ∀ j x y, 0 ≤ W j x y) (hl : Potential.Power.Linear V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j k t,
      (∫ s in Potential.band k, G j (t+s)) ≤ C * ((j:ℝ)+1) := by
  obtain ⟨A,hA,hA'⟩ := hl
  refine ⟨2*A/π,by positivity,fun j k t => ?_⟩
  have hk : -(k:ℝ) ≤ k := (neg_nonpos.mpr (Nat.cast_nonneg k)).trans (Nat.cast_nonneg k)
  rw [Potential.band, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hk,
    intervalIntegral.integral_comp_add_left]
  apply le_of_mul_le_mul_left _ pi_pos
  have he := radial_charge h hw j (add_le_add_right hk t)
  refine he.trans ?_
  rw [← mul_assoc, mul_div_cancel₀ _ pi_pos.ne']
  linarith only [(abs_le.mp (hA' j (t+k))).2, (abs_le.mp (hA' j (t+ -(k:ℝ)))).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
