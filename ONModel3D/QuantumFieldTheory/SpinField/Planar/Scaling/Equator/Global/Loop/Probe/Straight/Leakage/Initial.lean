module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Transfer
public import UniqueCFT.Entropy.Loop.Time
import Mathlib.Tactic.Linarith

/-! # Initial arm bound from the disk remainder

The initial bound depends on the center of the window. Its growth
under forward translation is controlled by the strip bound alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M K D : ℝ}

theorem arm_le_straight (hs : StripEntropy S M) {u : ℝ} (hu : 0 < u) (t : ℝ) :
    arm S u t ≤ straightLog S t := by
  have ha : ArmLaw (relativeContact S (exp t) (fun _ => 1)) (straightLog S t) :=
    relative_armLaw hs (exp_pos t) unitMask (angleMask_add _ _)
  have h := (ha.ratio_le_slope hu).trans ha.slope_bound
  rw [armLimit_one hs (exp_pos t) hu.le,mul_comm u] at h
  exact h

/-- The additive part of the bound can be carried across all radial
translates needed for an arbitrary number of polygon comparisons. -/
structure Initial (S : Finset Sweep.Site → ℝ) (k : ℕ) (H : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ H t
  shift : ∀ t z, 0 ≤ z → H (t+z) ≤ H t * (1+z)
  arm : ∀ t u, 0 < u → (∫ s in Potential.band k, arm S u (t+s)) ≤ H t

theorem initial (h : LogEstimate S M K D) (k : ℕ) :
    ∃ H, Initial S k H := by
  let H (t : ℝ) := (D - diskLog S (t + -(k:ℝ))) / π + K * (2 * k + 1)
  have hK (t : ℝ) : K ≤ H t := by
    unfold H
    exact le_add_of_nonneg_of_le (div_nonneg (sub_nonneg.mpr (h.disk _)) pi_pos.le)
      (le_mul_of_one_le_right h.constant (le_add_of_nonneg_left (by positivity)))
  refine ⟨H,fun t => h.constant.trans (hK t),?_,?_⟩
  · intro t z hz
    let a := t + -(k:ℝ)
    have ha : a ≤ a+z := le_add_of_nonneg_right hz
    have hp := intervalIntegral.integral_nonneg (μ := volume) ha
      (fun s _ => h.entropy.straight_nonneg s)
    have he := (mul_nonneg pi_pos.le hp).trans (h.cumulative ha)
    have hh : H (t+z) ≤ H t + K*z := by
      have hh' : t+z+ -(k:ℝ) = a+z := by unfold a; ring
      unfold H
      rw [hh']
      apply le_of_mul_le_mul_left _ pi_pos
      rw [mul_add π,mul_add π,mul_add π (_ / π),mul_div_cancel₀ _ pi_pos.ne',
        mul_div_cancel₀ _ pi_pos.ne']
      unfold a at *
      linarith only [he]
    rw [mul_add,mul_one]
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hK t) hz))
  intro t u hu
  have hi : IntegrableOn (fun s => straightLog S (t+s)) (Potential.band k) :=
    (h.entropy.continuous_straight.comp
      (continuous_const.add continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  refine (integral_mono (arm_integrable h.entropy hu t k) hi
    (fun s => arm_le_straight h.entropy hu (t+s))).trans ?_
  have hk : -(k:ℝ) ≤ k := (neg_nonpos.mpr (Nat.cast_nonneg k)).trans (Nat.cast_nonneg k)
  rw [Potential.band,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hk,
    intervalIntegral.integral_comp_add_left]
  apply le_of_mul_le_mul_left _ pi_pos
  refine (h.cumulative (add_le_add_right hk t)).trans ?_
  unfold H
  rw [mul_add,mul_div_cancel₀ _ pi_pos.ne']
  linarith only [h.disk (t+k),mul_nonneg pi_pos.le h.constant]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
