module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Average.Definition
import Mathlib.Tactic.Linarith

/-! An interval where the running maximum increases by at most one
provides all comparisons needed for two ordinary marked radii in
that interval. There is no dependence on the gap between them. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record

open NonGaussian StatisticalMechanics.PhaseDiagram
open IntegerCharge.Growth.History
open Scaling.Collision.Fusion (A B)
open Scaling.Thermal.Length (X)
open Scaling.Thermal.Length.Marked (Wide)
open Region.Sparse (critical)

variable {α H ρ : ℝ}

private theorem enlarge {f : ℕ → ℝ} {q K C : ℝ} {n : ℕ}
    (h : Charge.Regular f q K n) (hp : 0 < f n) (hc : K ≤ C) :
    Charge.Regular f q C n :=
  fun i hi hin => (h i hi hin).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) hp.le)

private theorem from_logs {ν : State} {D : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) {i j : ℕ}
    (h : density ν j + charge ν i ≤ D + (density ν i + charge ν j)) :
    A ν (2^j) * B ν (2^i) ≤ (2:ℝ)^D * (A ν (2^i) * B ν (2^j)) := by
  have ha (k : ℕ) : 0 < A ν (2^k) := Threshold.boxDensity_pos hν (by positivity)
  have hb (k : ℕ) : 0 < B ν (2^k) := Qualification.amplitude_pos hν _
  have he (k : ℕ) : Real.logb 2 (A ν (2^k)) = density ν k := Qualification.log_density hν k
  apply (Real.logb_le_logb one_lt_two (mul_pos (ha j) (hb i))
    (mul_pos (by positivity) (mul_pos (ha i) (hb j)))).mp
  rw [Real.logb_mul (ha j).ne' (hb i).ne',
    Real.logb_mul (by positivity) (mul_pos (ha i) (hb j)).ne',
    Real.logb_mul (ha i).ne' (hb j).ne', Real.logb_rpow (by norm_num) (by norm_num), he j, he i]
  exact h

theorem wide (hα : 0 < α) (hα' : α < 1/8) (hH : 1 ≤ H)
    (hu : ∀ j : ℕ, Charge.Regular (X betaChi) (1+α) H (2^j))
    (hρ : 3-α < ρ) (hr : ρ < 3) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i j : ℕ, i+10 ≤ j →
      saved (XY.freeState betaChi) ρ j ≤ saved (XY.freeState betaChi) ρ i + 1 →
      Wide α ρ C critical i j := by
  obtain ⟨D, _, hd⟩ := Record.compare hα hα' hH hu hρ hr
  obtain ⟨K, hK, hk⟩ := Record.regular hα hα' hH hu hρ hr
  let C := max (max H K) ((2:ℝ)^(2*D+1))
  have hm : H ≤ C := (le_max_left ..).trans (le_max_left ..)
  have hb : K ≤ C := (le_max_right ..).trans (le_max_left ..)
  let ν := XY.freeState betaChi
  have hν : IsFreeBoundaryState betaChi ν := Threshold.free_at_chi
  have hx := Threshold.boxSum_pos hν
  have hp := Qualification.amplitude_pos hν
  refine ⟨C, hK.trans hb, fun i j hij h =>
    ⟨hij, enlarge (hu i) (hx _) hm, enlarge (hu j) (hx _) hm,
      enlarge (hk i) (hp _) hb, enlarge (hk j) (hp _) hb, ?_⟩⟩
  have hd' : density ν j + charge ν i ≤ 2*D+1 + (density ν i + charge ν j) := by
    change saved ν ρ j ≤ saved ν ρ i + 1 at h
    have hl : -D ≤ saved ν ρ j - (density ν j - charge ν j) := (abs_le.mp (hd j)).1
    have ht : saved ν ρ i - (density ν i - charge ν i) ≤ D := (abs_le.mp (hd i)).2
    linarith only [hl,ht,h]
  have ha : 0 < A ν (2^i) := Threshold.boxDensity_pos hν (by positivity)
  exact (from_logs hν hd').trans (mul_le_mul_of_nonneg_right (le_max_right ..)
    (mul_pos ha (hp _)).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record
