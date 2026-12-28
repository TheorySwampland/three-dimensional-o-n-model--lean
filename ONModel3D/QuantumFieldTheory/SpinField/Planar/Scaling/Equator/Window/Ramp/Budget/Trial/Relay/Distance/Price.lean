module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Error
import Mathlib.Tactic.Ring

/-! Charge each adjacent pair of active lengths to a fixed multiple
of the normalized long-step moment. Inactive steps contribute zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}
open Plan.Scale
open Smoothing (K mass w)

variable {b s n r d p : ℕ} {o : Site} {A M : ℝ}
open NonGaussian.Qualification (amplitude amplitude_pos)

theorem Long.chosen_error (h : Long ν b A) (hν : IsFreeBoundaryState betaChi ν)
    (ha : 0 ≤ A) (hb : 1 ≤ b) (hr : 1 ≤ r) (hd : 128 * r ≤ d) (o : Site)
    (hs : 1 ≤ s) (hu : 64 * b * s ≤ d) :
    (∫ σ, detail ν r d o b (chosen b r s) 1 σ ∂(Collar.localLaw o d).toMeasure) ≤
      costFactor A b * (amplitude ν d / amplitude ν r) * ((s : ℝ) / d) ^ b := by
  by_cases ht : 2 * r ≤ b * s
  · rw [chosen, ite_eq_left ht]
    exact h.error_scaled hν ha hb hr hd o hs hu (by omega)
  simp only [chosen, ite_eq_right ht, detail_eq, integral_zero]
  have hp := amplitude_pos hν d
  have hq := amplitude_pos hν r
  unfold costFactor
  positivity

def detailFactor (A : ℝ) (b : ℕ) := 2 * costFactor A b * 2 ^ b

theorem Long.chosen_step (h : Long ν b A) (hν : IsFreeBoundaryState betaChi ν)
    (ha : 0 ≤ A) (hb : 1 ≤ b) (hr : 1 ≤ r) (hd : 128 * r ≤ d) (o : Site)
    (hs : 1 ≤ s) (hu : 64 * b * (2 * s) ≤ d) :
    (∫ σ, detail ν r d o b (chosen b r s) (chosen b r (2 * s)) σ
      ∂(Collar.localLaw o d).toMeasure) ≤
      detailFactor A b * (amplitude ν d / amplitude ν r) * ((s : ℝ) / d) ^ b := by
  have hst : s ≤ 2 * s := by omega
  have h₁ := h.chosen_error hν ha hb hr hd o hs ((Nat.mul_le_mul_left _ hst).trans hu)
  have h₂ := h.chosen_error hν ha hb hr hd o (hs.trans hst) hu
  have hc (k : ℕ) := (continuous_detail ν r d o b k 1).integrable_of_hasCompactSupport
    (μ := (Collar.localLaw o d).toMeasure) (.of_compactSpace _)
  have h₃ := integral_mono_of_nonneg
    (ae_of_all _ (detail_nonneg ν r d o b (chosen b r s) (chosen b r (2 * s))))
    ((hc (chosen b r s)).add (hc (chosen b r (2 * s))))
    (ae_of_all _ (detail_triangle ν r d o b (chosen b r s) (chosen b r (2 * s))))
  simp only [Pi.add_apply] at h₃
  rw [integral_add (hc _) (hc _)] at h₃
  have hv : 0 ≤ costFactor A b * (amplitude ν d / amplitude ν r) :=
    mul_nonneg (by unfold costFactor; positivity)
      (div_pos (amplitude_pos hν d) (amplitude_pos hν r)).le
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hst) (Nat.cast_nonneg d)) b) hv
  refine (h₃.trans (add_le_add (h₁.trans h₄) h₂)).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_two, mul_div_assoc, mul_pow, detailFactor]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
