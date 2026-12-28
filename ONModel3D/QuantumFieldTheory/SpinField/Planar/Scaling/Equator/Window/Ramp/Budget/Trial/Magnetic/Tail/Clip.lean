module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Tail.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Factor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise cutoff estimates relative to the positive sign channel -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs.Tail

def clipped (j : Tag) (i : Fin 2) (σ : Channel.Field) : ℝ :=
  Relay.clipped (Relay.reading j.2.1 j.2.2 σ) i

theorem continuous_clipped (j : Tag) (i : Fin 2) : Continuous (clipped j i) :=
  (Relay.continuous_clipped i).comp (Relay.continuous_reading _ _)

variable {q : ℕ}

theorem clip_error (hq : 2 ≤ q) (j : Tag) (i : Fin 2) (σ : Channel.Field) :
    |leg j i σ - clipped j i σ| ≤ penalty j q σ / 4 := by
  let u := Relay.reading j.2.1 j.2.2 σ
  rcases le_total ‖u‖ (1/4) with h|h
  · have he : clipped j i σ = leg j i σ := Relay.clipped_small u h i
    rw [he,sub_self,abs_zero]
    exact div_nonneg (penalty_nonneg ..) (by norm_num)
  have hr : ‖u‖ ≤ radius j σ := norm_le_radius j σ
  have hp := pow_le_pow_right₀ (by linarith : 1 ≤ 4 * radius j σ) hq
  change |u i - Relay.clipped u i| ≤ (4 * radius j σ) ^ q / 4
  rw [abs_sub_comm]
  nlinarith [Relay.clip_error u i, pow_le_pow_left₀ (norm_nonneg u) hr 2]

theorem leg_bound (hq : 2 ≤ q) (j : Tag) (i : Fin 2) (σ : Channel.Field) :
    |leg j i σ| ≤ 1 + penalty j q σ := by
  have h : |clipped j i σ| ≤ 1/4 := Relay.abs_clipped _ _
  linarith [abs_sub_abs_le_abs_sub (leg j i σ) (clipped j i σ),
    clip_error hq j i σ,penalty_nonneg j q σ]

theorem raw_error (hq : 2 ≤ q) (j : Tag) (p : Sample) :
    |raw j p.1.1 (p.2 j) - channel j p| ≤ channel j p * penalty j q p.1.1 := by
  have he (i : Fin 2) :
      |Relay.answer (p.2 j) i * (leg j i p.1.1 - clipped j i p.1.1)| ≤
        penalty j q p.1.1 / 4 := by
    rw [abs_mul,Relay.abs_answer,one_mul]
    exact clip_error hq j i p.1.1
  have hh : raw j p.1.1 (p.2 j) - channel j p =
      ∑ i, Relay.answer (p.2 j) i * (leg j i p.1.1 - clipped j i p.1.1) := by
    simp only [raw_eq,channel,Relay.trial,Relay.law,Fin.sum_univ_two,clipped]
    ring
  rw [hh,Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ?_
  linarith [he 0,he 1,mul_le_mul_of_nonneg_right
    (channel_bound j p).1 (penalty_nonneg j q p.1.1)]

theorem product_error (hq : 2 ≤ q) (A : Finset Tag) (p : Sample) :
    |product A p.2 p.1.1 - factor A p| ≤ factor A p * loss A q p.1.1 := by
  induction A using Finset.induction_on with
  | empty => simp [product,factor,loss]
  | @insert j A hj ih =>
    let a := raw j p.1.1 (p.2 j)
    let b := channel j p
    let r := product A p.2 p.1.1
    let s := factor A p
    let e := penalty j q p.1.1
    have hp : 0 ≤ b := (channel_pos ..).le
    have hn : 0 ≤ s := (factor_pos ..).le
    have hc : |a - b| ≤ b * e := raw_error hq j p
    have ha : |a| ≤ b * (1 + e) := by
      linarith [abs_sub_abs_le_abs_sub a b,abs_of_nonneg hp]
    rw [loss_insert hj,show product (insert j A) p.2 p.1.1 = a * r from prod_insert hj,
      show factor (insert j A) p = b * s from prod_insert hj,
      show a * r - b * s = (a - b) * s + a * (r - s) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hn,abs_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_right hc hn)
      (mul_le_mul ha ih (abs_nonneg _) ((abs_nonneg _).trans ha))).trans
      (le_of_eq (by unfold e s; ring))

end Signs.Tail

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
