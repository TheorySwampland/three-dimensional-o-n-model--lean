module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! With the rounded wall size, every compact planar window of
half-width below twice the disk radius fits inside the square.
A second open disk lies completely outside. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Equator.Plane (place)
open Thermal.Exclusion.Detection.Positive (size square)
open Positive.Rank (Patch)
open Positive.Disk.Split (Mask)
open Equator.Loop.Time.Light.Plane (samplePoint)
open UniqueCFT.Entropy
open Angle (exchange)
open scoped Topology

variable {h : ℕ} {i : ℕ} {t : ℕ → ℝ} {M : ℕ → ℕ} {a : ℝ} {D : Set ℂ}

open Metric
open Equator.Loop.Time.Light.Edge (frame mem_frame)

variable {l : Filter ℕ} (ht : Tendsto t l atTop)
    (hM : Tendsto (fun i => (M i : ℝ) / Real.exp (t i)) l (𝓝 1))

include ht hM

theorem size_limit (ha : 0 < a) :
    Tendsto (fun i => Real.exp (-(t i)) * size a (M i)) l (𝓝 (2*a)) := by
  have hx : Tendsto (fun i => Real.exp (-(t i)) * (2*a*(M i : ℝ))) l (𝓝 (2*a)) := by
    have hw := hM.const_mul (2*a)
    rw [mul_one] at hw
    refine hw.congr fun i => ?_
    rw [Real.exp_neg,div_eq_inv_mul,mul_left_comm]
  have he := hx.add (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht)
  rw [add_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hx he (fun i => ?_) (fun i => ?_)
  · exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Real.exp_pos _).le
  have hv : (size a (M i) : ℝ) < 2*a*(M i : ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  simpa only [mul_add,mul_one,Function.comp_apply] using
    mul_le_mul_of_nonneg_left hv.le (Real.exp_pos (-(t i))).le

theorem near (ha : 0 < a) {b : ℝ} (hb : b < 2*a) :
    ∀ᶠ i in l, ∀ v : Sweep.Site, |(samplePoint t i v).re| ≤ b →
      |(samplePoint t i v).im| ≤ b → exchange (place v) ∈ square (size a (M i)) := by
  filter_upwards [(size_limit ht hM ha).eventually_const_le hb] with i hi v h₁ h₂
  exact (horizontal (t := t) (i := i) v).mpr ⟨h₁.trans hi,h₂.trans hi⟩

def distant (a : ℝ) : ℂ := ((8*a : ℝ) : ℂ)

theorem far (ha : 0 < a) :
    ∀ᶠ i in l, ∀ v ∈ frame t i (closedBall (distant a) a) (isCompact_closedBall _ _),
      exchange (place v) ∉ square (size a (M i)) := by
  filter_upwards [(size_limit ht hM ha).eventually_le_const (show 2*a < 3*a by linarith)]
    with i hi v hv hx
  have hu := (horizontal (t := t) (i := i) v).mp hx
  have hn := mem_closedBall.mp ((mem_frame t i _ _ v).mp hv)
  have h₁ : ‖samplePoint t i v‖ ≤ 6*a :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [hu.1,hu.2,hi])
  have h₂ : ‖distant a‖ = 8*a := by
    rw [distant,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [dist_comm,dist_eq_norm] at hn
  linarith only [h₁,h₂,hn,ha,norm_le_norm_sub_add (distant a) (samplePoint t i v)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale
end
