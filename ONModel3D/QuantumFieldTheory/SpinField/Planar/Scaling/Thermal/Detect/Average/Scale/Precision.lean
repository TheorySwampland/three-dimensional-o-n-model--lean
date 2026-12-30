module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Actual precision on a pair of integer radii, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Scale

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Scale

section

variable {β : ℝ} {T : ℕ}

open MeasureTheory NonGaussian Threshold Qualification

variable (β) in
/-- The growth of the two correlations at all radii up to T. -/
structure Growth (ν : State) (α C : ℝ) (T : ℕ) : Prop where
  free : Row β ν
  pos : 0 < α
  small : α ≤ 1/8
  constant : 1 ≤ C
  density : ∀ r : ℕ, 1 ≤ r → r ≤ T →
    Threshold.axial ν r ≤ C * Threshold.boxDensity ν r ∧ Threshold.boxDensity ν r ≤ C * Threshold.axial ν r
  magnetic : ∀ r R : ℕ, 1 ≤ r → r ≤ R → R ≤ T →
    ((R:ℝ)/r)^(1+α) ≤ C * (Threshold.axial ν r / Threshold.axial ν R)
  gain : ∀ r R : ℕ, 1 ≤ r → r ≤ R → R ≤ T →
    ((R:ℝ)/r)^α ≤ C * (relative ν r / relative ν R)
  harmonic : ∀ r R : ℕ, 1 ≤ r → r ≤ R → R ≤ T →
    Qualification.amplitude ν r / Qualification.amplitude ν R ≤ C * ((R:ℝ)/r)^(3/2-α)

variable {ν : State} {α C : ℝ} {r R : ℕ}

theorem relative_pos (hν : Row β ν) (r : ℕ) :
    0 < relative ν r := div_pos (hν.amplitude_pos _) (hν.axial_pos _)

namespace Growth
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Growth

variable (a : Growth β ν α C T)
include a

theorem constant_pos : 0 < C := zero_lt_one.trans_le a.constant

theorem volume (hr : 1 ≤ r) (hT : r ≤ T) :
    (r:ℝ)^3 * Threshold.axial ν r ≤ C * boxSum ν r ∧
      boxSum ν r ≤ C * ((r:ℝ)^3 * Threshold.axial ν r) := by
  obtain ⟨hl,hu⟩ := a.density r hr hT
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  rw [Threshold.boxDensity,← mul_div_assoc,le_div_iff₀ (by positivity)] at hl
  rw [Threshold.boxDensity,div_le_iff₀ (by positivity)] at hu
  rw [mul_comm _ (Threshold.axial ν r),← mul_assoc]
  exact ⟨hl,hu⟩

theorem relative_upper (hr : 1 ≤ r) (hR : r ≤ R) (hT : R ≤ T) :
    relative ν r / relative ν R ≤ C^2 * ((R:ℝ)/r)^(1/2 - 2*α) := by
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hq : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hR)
  have ht := div_pos hq hp
  have hc := a.constant_pos
  rw [relative_ratio,div_le_iff₀ (div_pos (Row.axial_pos a.free _) (Row.axial_pos a.free _))]
  refine (a.harmonic r R hr hR hT).trans ?_
  rw [show (3:ℝ)/2-α = (1/2-2*α)+(1+α) by ring,Real.rpow_add ht,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (a.magnetic r R hr hR hT)
    (by positivity : 0 ≤ C * ((R:ℝ)/r)^(1/2-2*α))).trans_eq (by ring)

end Growth

end

section

variable {β : ℝ} {T : ℕ}

open Filter NonGaussian Threshold Qualification

variable {ν : State} {α C N h : ℝ} {r R s j : ℕ}

theorem precision_pos (hν : Row β ν) (α : ℝ) (hr : 1 ≤ r) (hR : 1 ≤ R) :
    0 < precision α ν R r := by
  have ht := div_pos (Nat.cast_pos.mpr hR : 0 < (R:ℝ)) (Nat.cast_pos.mpr hr)
  exact mul_pos (Real.rpow_pos_of_pos ht _)
    (div_pos (relative_pos hν _) (relative_pos hν _))

theorem precision_mul (hν : Row β ν) (α : ℝ) (hs : 1 ≤ s) (R r : ℕ) :
    precision α ν R s * precision α ν s r = precision α ν R r := by
  have ht : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  unfold precision
  rw [mul_mul_mul_comm,← Real.mul_rpow (by positivity) (by positivity),
    div_mul_div_cancel₀ ht.ne',mul_comm (relative ν s / relative ν R),
    div_mul_div_cancel₀ (relative_pos hν s).ne']

theorem precision_eq (hν : Row β ν) (α : ℝ) (hr : 1 ≤ r)
    (hn : 1 < (R:ℝ)/r) :
    precision α ν R r = ((R:ℝ)/r) ^ (Scale.m α (Q ν r ((R:ℝ)/r)) (D ν r ((R:ℝ)/r))) := by
  have ht := zero_lt_one.trans hn
  have hb := div_pos (hν.amplitude_pos r) (hν.amplitude_pos R)
  have hg := div_pos (hν.axial_pos r) (hν.axial_pos R)
  rw [precision,relative_ratio,Scale.m,d,Q,D,radius_one hr,
    show ∀ x y : ℝ, x + epsilon α - y + epsilon α = 2 * epsilon α + (x-y) by
      intro x y; ring,Real.rpow_add ht,Real.rpow_sub ht,Real.rpow_logb ht hn.ne' hb,
      Real.rpow_logb ht hn.ne' hg]

theorem precision_dyadic (hν : Row β ν) (α : ℝ) (hn : 1 < ratio R j) :
    precision α ν R (2^j) = ratio R j ^
      (Scale.m α (Q ν (2^j) (ratio R j)) (D ν (2^j) (ratio R j))) := by
  rw [ratio_eq] at hn ⊢
  exact precision_eq hν α (one_le_pow₀ one_le_two) hn

namespace Growth
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Growth

variable (a : Growth β ν α C T)
include a

theorem precision_bound (hr : 1 ≤ r) (hR : r ≤ R) (hT : R ≤ T) :
    ((R:ℝ)/r)^α ≤ C * precision α ν R r ∧
      precision α ν R r ≤ C^2 * ((R:ℝ)/r) := by
  have ht := (one_le_div (Nat.cast_pos.mpr hr : 0 < (r:ℝ))).mpr (Nat.cast_le.mpr hR)
  have hp := zero_lt_one.trans_le ht
  have he := epsilon_pos a.pos
  constructor
  · exact (a.gain r R hr hR hT).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (div_pos (relative_pos a.free _) (relative_pos a.free _)).le
        (Real.one_le_rpow ht (by positivity))) a.constant_pos.le)
  · refine (mul_le_mul_of_nonneg_left (a.relative_upper hr hR hT)
      (by positivity : 0 ≤ ((R:ℝ)/r)^(2 * epsilon α))).trans ?_
    rw [mul_left_comm,← Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le ht
      (by linarith only [epsilon_le a.pos a.small,a.pos])) (sq_nonneg _)

theorem double (hr : 1 ≤ r) (hT : 2*r ≤ T) : precision α ν (2*r) r ≤ 2 * C^2 := by
  have ht : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  refine (a.precision_bound hr (by omega : r ≤ 2*r) hT).2.trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_two,mul_div_cancel_right₀ _ ht.ne',mul_comm]

end Growth

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Scale
end
