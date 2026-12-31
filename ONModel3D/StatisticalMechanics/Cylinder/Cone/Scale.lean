module

public import ONModel3D.StatisticalMechanics.Cylinder.Cone.Control
public import ONModel3D.StatisticalMechanics.Cylinder.Excess.Scale
import Mathlib.Tactic

/-! The fixed aspect ratio and the lower endpoint of the field window.
For coefficients of order one over L times the square root of the
volume, the cubic logarithmic error is of order L to the power
minus one half plus twice delta. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone

open Filter
open Shape (widths volume width_pos)
open Excess (lower)
open scoped Topology

def size (M : ℕ) (C : ℝ) (L : ℕ+) := C / ((L.val:ℝ) * Real.sqrt (volume L M))

def span (N : ℕ+) (M : ℕ) (ρ m δ C : ℝ) (L : ℕ+) :=
  radius N (Shape.field L ρ m (lower δ L)) (size M C L)

def error (N : ℕ+) (M : ℕ) (ρ m δ C : ℝ) (L : ℕ+) :=
  4 * (volume L M * Shape.field L ρ m (lower δ L)) * (2 / span N M ρ m δ C L)^3

variable {ρ m δ C : ℝ} {M : ℕ} (N : ℕ+)

theorem span_eq (hM : 0 < M) (hρ : 0 < ρ) (hm : 0 < m) (hC : 0 < C) (δ : ℝ)
    (L : ℕ+) :
    span N M ρ m δ C L = (ρ * Real.sqrt M / (4 * N.val * m * C)) *
      (L.val:ℝ)^(1/2-δ) := by
  have hL := width_pos L
  have hn := N.pos
  have hv : Real.sqrt (volume L M) = Real.sqrt M * ((L.val:ℝ) * Real.sqrt L.val) := by
    rw [volume, Real.sqrt_mul (Nat.cast_nonneg _), pow_succ, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hL.le]
  rw [span, radius, size, hv, Shape.field, lower, Real.rpow_neg hL.le, Real.rpow_sub hL,
    ← Real.sqrt_eq_rpow]
  field_simp

theorem span_large (hM : 0 < M) (hρ : 0 < ρ) (hm : 0 < m) (hC : 0 < C)
    (hd : δ < 1/32) :
    Tendsto (span N M ρ m δ C) widths atTop := by
  have hn := N.pos
  have ha : 0 < ρ * Real.sqrt M / (4 * N.val * m * C) := by positivity
  have hb : 0 < 1/2 - δ := by linarith only [hd]
  exact (((tendsto_rpow_atTop hb).comp Skew.width_limit).const_mul_atTop ha).congr
    fun L => (span_eq N hM hρ hm hC δ L).symm

theorem error_small (hM : 0 < M) (hρ : 0 < ρ) (hm : 0 < m) (hC : 0 < C)
    (hd : δ < 1/32) :
    Tendsto (error N M ρ m δ C) widths (𝓝 0) := by
  let B := ρ * Real.sqrt M / (4 * N.val * m * C)
  have hn := N.pos
  have hb : 0 < B := by unfold B; positivity
  have ha : 0 < 3 * (1/2-δ) - (1-δ) := by linarith only [hd]
  have ht := (((tendsto_rpow_atTop ha).comp Skew.width_limit).inv_tendsto_atTop).const_mul
    (4 * (M * ρ / m) * (2/B)^3)
  rw [mul_zero] at ht
  refine ht.congr fun L => ?_
  have hL := width_pos L
  change _ * ((L.val:ℝ)^(3 * (1/2-δ) - (1-δ)))⁻¹ = _
  rw [error, span_eq N hM hρ hm hC, Real.rpow_sub hL, inv_div,
    mul_comm (3:ℝ) (1/2-δ), Real.rpow_sub hL 1, Real.rpow_one,
    show (3:ℝ) = (↑(3:ℕ) : ℝ) by norm_num, Real.rpow_mul_natCast hL.le,
    volume, Shape.field, lower, Real.rpow_neg hL.le]
  change _ = 4 * _ * (2 / (B * _))^3
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone
end
