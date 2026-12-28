module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Error
import Mathlib.Tactic.Linarith

/-! The two scale estimates entering the square-root interpolation.
Short separations use the uniform probability cap. -/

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
open NonGaussian.Qualification (amplitude amplitude_pos amplitude_antitone)
open Smoothing (price price_one)

variable {B : ℝ}

theorem score_power (i : Distance) (hν : IsFreeBoundaryState betaChi ν)
    (hd : r ≤ d) (o : Site) (p : ℕ) (ha : 2 ≤ A) :
    (∫ σ, i.score betaChi ν (move o (box d)) (move o (box r)) σ ^ p
      ∂(Collar.localLaw o d).toMeasure) ≤ A ^ p := by
  have ht := i.score_upper (resamplesWindow_of_gibbs (free_isGibbs hν) _) (cube_inside o hd)
  refine (integral_mono_of_nonneg
    (ae_of_all _ fun σ => pow_nonneg (i.score_nonneg betaChi ν _ _ σ) p)
    (integrable_const _) (ae_of_all _ fun σ =>
      pow_le_pow_left₀ (i.score_nonneg _ _ _ _ _) ((ht σ).trans ha) p)).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

theorem short_scale (hβ : 0 ≤ β) (hu : β < 3) (hs : 1 ≤ s) (ht : s ≤ 2 * r) :
    2 ≤ 16 * ((r : ℝ) / s) ^ β := by
  have hv : (1:ℝ) / 2 ≤ (r:ℝ) / s := by
    rw [div_le_div_iff₀ two_pos (Nat.cast_pos.mpr hs), one_mul, mul_comm]
    exact_mod_cast ht
  have hp := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2) hv hβ
  have hw := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) hu.le
  norm_num at hw
  linarith only [hp,hw]

theorem near_scale (hd : 1 ≤ d) (h : (d : ℝ) ≤ B * r) :
    2 ≤ (2 * B ^ 2) * ((r : ℝ) / d) ^ 2 := by
  have hs : 1 ≤ B * ((r : ℝ) / d) := by
    rw [← mul_div_assoc, one_le_div (Nat.cast_pos.mpr hd)]
    exact h
  rw [mul_assoc, ← mul_pow]
  exact le_mul_of_one_le_right zero_le_two (one_le_pow₀ hs)

theorem high_average (h : square.Averaged ν (decay β) p A) (hβ : 0 ≤ β)
    (hA : 0 ≤ A) (ha : A ≤ B) (hb : 1 ≤ b) (hs : 1 ≤ s) (hr : 1 ≤ r) (o : Site)
    (hl : 2 * r ≤ b * s) (hd : 64 * b * s ≤ d) :
    (∫ σ, square.block ν r (move o (box d)) o (b * s) σ ^ p
      ∂(Collar.localLaw o d).toMeasure) ≤ (B * ((r : ℝ) / s) ^ β) ^ p := by
  rw [mul_assoc] at hd
  have ht := h hr hl (show 2 * (b * s) ≤ d by omega) o
  rw [mul_div_assoc, decay_ratio] at ht
  have hz : (s : ℝ) ≤ ((b * s : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_left s hb)
  have hv := Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left (Nat.cast_nonneg r) (Nat.cast_pos.mpr hs) hz) hβ
  exact ht.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul ha hv (by positivity) (hA.trans ha)) p)

theorem low_detail (h : Long ν b M) (hν : IsFreeBoundaryState betaChi ν)
    (hm : 0 ≤ M) (ha : costFactor M b ≤ B) (hb : 1 ≤ b) (hs : 1 ≤ s)
    (hr : 1 ≤ r) (o : Site) (hd : 128 * r ≤ d) (hu : 64 * b * s ≤ d) (hl : 2 * r ≤ b * s) :
    (∫ σ, detail ν r d o b s 1 σ ∂(Collar.localLaw o d).toMeasure) ≤ B * ((s : ℝ) / d) ^ b := by
  have hv := (div_le_one (amplitude_pos hν r)).mpr (amplitude_antitone hν (by omega : r ≤ d))
  have hn : 0 ≤ costFactor M b := by unfold costFactor; positivity
  exact (h.error_scaled hν hm hb hr hd o hs hu (by omega)).trans
    (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hn hv).trans ha) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
