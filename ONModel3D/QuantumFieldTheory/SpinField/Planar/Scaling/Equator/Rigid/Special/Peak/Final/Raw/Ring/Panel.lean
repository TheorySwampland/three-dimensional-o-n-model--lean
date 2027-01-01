module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Double
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual physical parameters for one angular patch and its
twofold extension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u h R q a b r L : ℝ} {x : Point 2}

def panel (t s u R h : ℝ) (x : Point 2) : Tile where
  t := t
  s := s
  u := u
  h := h
  center := x
  side := extent s u R
  speed := exp t * J s x u
  width := h*breadth t s x u

structure Narrow (s h : ℝ) : Prop where
  positive : 0 < h
  sensor : h ≤ 1/100
  scaled : 1000*h ≤ width s * √s

theorem speed_product (t : ℝ) (hs : 0 < s) (hu : 0 ≤ u) (x : Point 2) :
    exp t*J s x u = exp t*U s x u*speed u (Q s x) := by
  rw [speed_eq hs hu,mul_assoc]

theorem breadth_bound (t : ℝ) (hs : 0 < s) (ht : u ∈ Icc (0:ℝ) 1) (x : Point 2) :
    breadth t s x u ≤ exp t*U s x u/√s := by
  have hu := ht.1
  have hq := Q_nonneg hs.le x
  have hp := D_pos hs.le x
  have hr := sqrt_pos.mpr hs
  have he : 1+u^2*Q s x ≤ (1+u*Q s x)^2 := by
    have hh := sq_nonneg u
    have hi : u^2*Q s x ≤ 2*u*Q s x := by
      exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_of_le_one_right hu ht.2,hu]) hq
    nlinarith only [hi,sq_nonneg (u*Q s x)]
  rw [breadth,chartScale,exp_shiftTime t hs.le,slot,quadratic_atPoint hs.le,
    div_right_comm,Source.Motion.U,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left (mul_pos (exp_pos _) hp).le (by positivity) he) hr.le

namespace Region

variable (e : Region s u R x)
include e

theorem wide (t : ℝ) (hh : Narrow s h) :
    Patch (panel t s u R h x).double (Source.Gate.scale t s u x) := by
  have hv := e.positive_extent
  have hu := U_pos e.curve.le x u
  refine ⟨e.curve,e.time,⟨hh.positive,hh.sensor⟩,mul_pos two_pos hv,?_,rfl,?_,rfl,?_⟩
  · change 1000*(2*extent s u R) ≤ ‖x‖
    linarith only [e.width_bound]
  · change 1000*(2*extent s u R)*(exp t*J s x u) ≤ _
    rw [speed_product _ e.curve e.time.1,Source.Gate.scale]
    linarith only [mul_le_mul_of_nonneg_left e.fits (mul_pos (exp_pos t) hu).le]
  change 1000*(h*breadth t s x u) ≤ _
  rw [← mul_assoc]
  have hp := sqrt_pos.mpr e.curve
  refine (mul_le_mul hh.scaled (breadth_bound t e.curve e.time x)
    (breadth_pos t e.curve x e.time.1).le (mul_pos (width_pos e.curve) hp).le).trans_eq ?_
  rw [Source.Gate.scale]
  field_simp

theorem mark (t : ℝ) (h : ℝ) :
    Patch.mark (panel t s u R h x) (Source.Gate.scale t s u x) =
      -(speed u (Q s x)/width s) • x := by
  rw [Patch.mark,Tile.sample,Tile.source,smul_zero,add_zero]
  change (Source.Gate.scale t s u x)⁻¹ • moving t s x u = _
  rw [moving,speed_product t e.curve e.time.1,smul_smul,Source.Gate.scale]
  have hw := width_pos e.curve
  have hu := U_pos e.curve.le x u
  congr 1
  field_simp

end Region
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
