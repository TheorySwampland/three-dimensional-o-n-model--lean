module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Panel
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use the same panel side, center and test ball for both small
curvatures. The frozen unit for the moment estimates may differ
between the two panels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}

def side (R : ℝ) := R/(10^5*(1+R))

def tile (d : Data) (u R : ℝ) (x : Point 2) : Tile :=
  { Radial.panel d.t d.s u R d.h x with side := side R }

def unit (d : Data) (u : ℝ) (x : Point 2) := Source.Gate.scale d.t d.s u x

def aim (d : Data) (x : Point 2) := -(4*exp d.t) • x

structure Box (d : Data) (u R ℓ : ℝ) (x : Point 2) : Prop where
  valid : d.Valid
  motion : u ∈ Icc (0:ℝ) 1
  large : 10^8 ≤ ℓ
  curvature : d.s*ℓ^4 ≤ 1/10000
  positive : 0 < R
  small : R ≤ ℓ/10^7
  center : ‖x‖ ∈ Icc (R/20) (20*R)
  narrow : d.h ≤ d.s^4

namespace Box

variable (b : Box d u R ℓ x)
include b

theorem length_pos : 0 < ℓ := lt_of_lt_of_le (by norm_num) b.large

theorem curvature_pos : 0 < d.s := b.valid.curve

theorem curve : d.s ≤ 1/10000 := by
  have he : 1 ≤ ℓ := by linarith only [b.large]
  exact (le_mul_of_one_le_right b.curvature_pos.le (one_le_pow₀ he)).trans b.curvature

theorem curvature_small : d.s*ℓ^2 ≤ 1/10000 := by
  have he : 1 ≤ ℓ := by linarith only [b.large]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he (by decide : 2 ≤ 4))
    b.curvature_pos.le).trans b.curvature

theorem one : d.s ≤ 1 := b.curve.trans (by norm_num)

theorem extent : 0 < side R := by have := b.positive; unfold side; positivity

theorem fits : side R ≤ 1/10^5 := by
  unfold side
  have hp := b.positive
  field_simp
  linarith only [hp]

theorem relative_side : side R ≤ R/10^5 := by
  have hp := b.positive
  exact div_le_div_of_nonneg_left hp.le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (le_add_of_nonneg_right hp.le))

theorem radius : ‖x‖ ≤ ℓ/10^4 := by
  linarith only [b.center.2,b.small,b.length_pos]

theorem center_side : ‖x‖ ≤ ℓ*side R := by
  have hp := b.positive
  rw [side,← mul_div_assoc,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right b.center.2 (by positivity : 0 ≤ 10^5*(1+R))).trans ?_
  have hh : 20*(10^5*(1+R)) ≤ ℓ := by linarith only [b.small,b.large]
  linarith only [mul_le_mul_of_nonneg_right hh hp.le]

theorem middle (hr : 10^6*d.s ≤ R) : d.s ≤ side R := by
  have hp := b.positive
  rw [side,le_div_iff₀ (by positivity)]
  have hh : d.s ≤ 1/10^8 := by
    have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 10^8) b.large 2) b.curvature_pos.le
    linarith only [hv,b.curvature_small]
  linarith only [hr,hp,mul_le_mul_of_nonneg_right hh hp.le]

theorem spatial (hv : ‖v‖ ≤ 1) : ‖(tile d u R x).source v‖ ≤ ℓ := by
  change ‖x+side R • v‖ ≤ _
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_of_nonneg b.extent.le]
  linarith only [mul_le_of_le_one_right b.extent.le hv,b.fits,b.radius,b.large]

theorem geometry : Raw.Radial.Region d.s u R x :=
  ⟨b.curvature_pos,b.motion,b.positive,b.center⟩

end Box
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
