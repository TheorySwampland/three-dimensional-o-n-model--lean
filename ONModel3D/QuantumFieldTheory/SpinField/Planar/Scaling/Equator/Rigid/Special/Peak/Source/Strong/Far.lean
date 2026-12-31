module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Dilation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The second chart sends the unbounded part of the stereographic
coordinate into a disk of twice the magnetic radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Motion (LengthPair Carries)
open scoped Topology
open scoped Classical

variable {P : LengthPair} {T d L R : ℝ} {x : Point 2}

theorem far_scale (hL : 0 < L) (hx : x ≠ 0) :
    let u := 2*L/radius x
    radius (u • L⁻¹ • x) = 2 ∧ ratio L x u = 1 + radius x/(2*L) := by
  intro u
  have hr := Stress.Geometry.radius_pos hx
  have hu : 0 < u := div_pos (by positivity) hr
  rw [Stress.Geometry.radius_smul hu.le,Stress.Geometry.radius_smul (inv_nonneg.mpr hL.le),
    ratio,quadratic,Stress.Geometry.radius_smul (inv_nonneg.mpr hL.le)]
  unfold u
  constructor <;> field_simp
  ring

theorem far (hc : Dilates P) (hT : 0 < T) (d : ℝ) (hx : x ≠ 0) :
    let L := T^(1/d)
    ∃ p y, radius p = 2 ∧ radius y ≤ 2*L ∧ min (radius x) L / 2 ≤ radius y ∧
      radius x ^ 6 * |scaled P d T x| = radius y ^ 6 * |P (logSize L p) 0 y| := by
  intro L
  let u := 2*L/radius x
  have hL : 0 < L := rpow_pos_of_pos hT _
  have hr := Stress.Geometry.radius_pos hx
  have hu : 0 < u := div_pos (by positivity) hr
  obtain ⟨ha,hb⟩ := far_scale hL hx
  refine ⟨u • L⁻¹ • x,(ratio L x u)⁻¹ • x,ha,?_,?_,weighted hc hT d hx hu.le⟩
  · rw [Stress.Geometry.radius_smul (inv_nonneg.mpr (ratio_pos L x hu.le).le),
      inv_mul_eq_div,div_le_iff₀ (ratio_pos L x hu.le),hb]
    field_simp
    linarith only [hL]
  rw [Stress.Geometry.radius_smul (inv_nonneg.mpr (ratio_pos L x hu.le).le),
    inv_mul_eq_div,le_div_iff₀ (ratio_pos L x hu.le),hb]
  have h₁ := mul_le_mul_of_nonneg_right (min_le_right (radius x) L) hr.le
  have h₂ := mul_le_mul_of_nonneg_right (min_le_left (radius x) L) hL.le
  field_simp
  linarith only [h₁,h₂,mul_pos hr hL]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
