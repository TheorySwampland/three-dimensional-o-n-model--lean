module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Amplitude
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Length
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The relative tangential speed is nearly constant on a full
annulus, even in the transition between the two angular regimes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u h R q a b r L : ℝ} {x : Point 2}

def speed (u q : ℝ) := (1+u^2*q)/(1+u*q)

def length (s R : ℝ) := R / width s

def count (s u R : ℝ) := 1+length s R*speed u (s*R^2)

def extent (s u R : ℝ) := R/(10^12*count s u R)

theorem speed_pos (hu : 0 ≤ u) (hq : 0 ≤ q) : 0 < speed u q := by
  unfold speed
  positivity

theorem speed_range (hu : u ∈ Icc (0:ℝ) 1) (hq : 0 ≤ q) :
    speed u q ∈ Icc u 1 := by
  have hp := hu.1
  have hh : 0 < 1+u*q := by positivity
  rw [speed,mem_Icc,le_div_iff₀ hh,div_le_iff₀ hh,one_mul]
  exact ⟨by linarith only [hu.2],add_le_add_right
    (mul_le_mul_of_nonneg_right (by simpa only [sq] using mul_le_of_le_one_right hu.1 hu.2) hq) _⟩

theorem count_pos (hs : 0 < s) (hu : 0 ≤ u) (hr : 0 < R) : 0 < count s u R := by
  have hh := speed_pos hu (show 0 ≤ s*R^2 by positivity)
  have hw := width_pos hs
  unfold count length
  positivity

theorem extent_pos (hs : 0 < s) (hu : 0 ≤ u) (hr : 0 < R) : 0 < extent s u R :=
  div_pos hr (mul_pos (by norm_num) (count_pos hs hu hr))

theorem extent_small (hs : 0 < s) (hu : 0 ≤ u) (hr : 0 < R) :
    10^12 * extent s u R ≤ R := by
  have hp := count_pos hs hu hr
  have hh : 1 ≤ count s u R :=
    le_add_of_nonneg_right (mul_pos (div_pos hr (width_pos hs))
      (speed_pos hu (by positivity))).le
  unfold extent
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [le_mul_of_one_le_right hr.le hh]

theorem speed_comparison (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : a ≤ 1600*b) (hh : b ≤ 1600*a) :
    speed u a ≤ 1600^2 * speed u b := by
  have h₁ : 1+u^2*a ≤ 1600*(1+u^2*b) := by
    linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg u)]
  have h₂ : 1+u*b ≤ 1600*(1+u*a) := by
    linarith only [mul_le_mul_of_nonneg_left hh hu]
  rw [speed,speed,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)

theorem speed_eq (hs : 0 < s) (hu : 0 ≤ u) (x : Point 2) :
    J s x u = U s x u * speed u (Q s x) := by
  have hh := Q_nonneg hs.le x
  unfold Source.Motion.J Source.Motion.U speed
  field_simp

structure Region (s u R : ℝ) (x : Point 2) : Prop where
  curve : 0 < s
  time : u ∈ Icc (0:ℝ) 1
  positive : 0 < R
  radial : ‖x‖ ∈ Icc (R/20) (20*R)

namespace Region

variable (e : Region s u R x)
include e

theorem center : 0 < ‖x‖ := (div_pos e.positive (by norm_num)).trans_le e.radial.1

theorem width_bound : 2000*extent s u R ≤ ‖x‖ := by
  linarith only [extent_small e.curve e.time.1 e.positive,e.radial.1,
    extent_pos e.curve e.time.1 e.positive]

theorem coordinate :
    Q s x ≤ 1600*(s*R^2) ∧ s*R^2 ≤ 1600*Q s x := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) e.radial.2 2
  have hl := pow_le_pow_left₀ (div_pos e.positive (by norm_num : (0:ℝ)<20)).le e.radial.1 2
  have h₁ : Source.quadratic x ≤ 1600*R^2 := by
    linarith only [quadratic_norm x,hh,sq_nonneg R]
  have h₂ : R^2 ≤ 1600*Source.quadratic x := by
    linarith only [hl,Source.Lattice.quadratic_lower x]
  unfold Q
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left h₁ e.curve.le],
    by linarith only [mul_le_mul_of_nonneg_left h₂ e.curve.le]⟩

end Region
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
