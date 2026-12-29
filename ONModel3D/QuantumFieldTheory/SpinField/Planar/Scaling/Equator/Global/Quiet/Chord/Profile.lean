module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Pin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The two circular graphs meet with the same height and tangent
for every admissible radius on the fixed chord. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart

variable {p t x y : ℝ} {j : End}

def front (t x : ℝ) := pin t 0 x

def back (p t x : ℝ) := pin (other p t) (tilt p) (x-2*p) - depth p

def profile (p t x : ℝ) :=
  if x ≤ meet p t then front t x else back p t x

def slope (p t x : ℝ) :=
  if x ≤ meet p t then tangent t 0 x else tangent (other p t) (tilt p) (x-2*p)

theorem tilt_bound (hp : Small p) : tilt p ∈ Icc 0 (2*p) :=
  ⟨mul_nonneg zero_le_two (arctan_pos.mpr hp.pos).le,
    mul_le_mul_of_nonneg_left (arctan_le_self hp.pos.le) zero_le_two⟩

theorem cosine (hp : Small p) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 3*p) :
    1/2 ≤ cos u := by
  have hh := (abs_le.mp (abs_cos_sub_cos_le u 0)).1
  rw [cos_zero,sub_zero,abs_of_nonneg hu] at hh
  linarith only [hh,hp.bound,hu']

theorem tilt_min (hp : Small p) : 1/2 ≤ cos (tilt p) :=
  cosine hp (tilt_bound hp).1 (by linarith only [(tilt_bound hp).2,hp.pos])

theorem angle_min (hp : Small p) (ht : t ∈ range p j) :
    1/2 ≤ cos (angle p t) :=
  cosine hp (by linarith only [(deflection hp ht).1,hp.pos])
    (by linarith only [(deflection hp ht).2,hp.pos])

theorem horizontal_join (hp : Small p) (ht : t ∈ range p j) :
    meet p t - 2*p + other p t*sin (tilt p) = other p t*sin (angle p t) := by
  unfold meet
  linarith only [horizontal hp ht]

theorem back_ne (hp : Small p) (ht : t ∈ range p j) : other p t ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by norm_num) (other_size hp ht).1)

theorem contact (hp : Small p) (ht : t ∈ range p j) :
    front t (meet p t) = back p t (meet p t) := by
  have hu : 0 ≤ cos (angle p t) := by linarith only [angle_min hp ht]
  rw [front,back,pin,pin,sin_zero,cos_zero,mul_zero,add_zero,horizontal_join hp ht,
    lift_angle (back_ne hp ht) hu,meet,lift_angle (hp.positive ht).ne' hu]
  linarith only [vertical hp ht]

theorem parallel (hp : Small p) (ht : t ∈ range p j) :
    tangent t 0 (meet p t) = tangent (other p t) (tilt p) (meet p t - 2*p) := by
  have hu : 0 < cos (angle p t) := by linarith only [angle_min hp ht]
  rw [tangent,tangent,sin_zero,mul_zero,add_zero,horizontal_join hp ht,
    grade,grade,lift_angle (back_ne hp ht) hu.le,meet,lift_angle (hp.positive ht).ne' hu.le]
  have ht' := hp.positive ht
  have hy := back_ne hp ht
  field_simp

theorem front_valid (hp : Small p) (hb : p ≤ 1/100000) (ht : t ∈ range p j)
    (hx : x ∈ Icc 0 (2*p)) : |x+t*sin 0| ≤ |t|/128 := by
  rw [sin_zero,mul_zero,add_zero,abs_of_nonneg hx.1,abs_of_pos (hp.positive ht)]
  linarith only [hb,hx.2,(hp.radius ht).1]

theorem back_valid (hp : Small p) (hb : p ≤ 1/100000) (ht : t ∈ range p j)
    (hx : x ∈ Icc 0 (2*p)) :
    |x-2*p + other p t*sin (tilt p)| ≤ |other p t|/128 := by
  apply (abs_add_le _ _).trans
  rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_mul]
  have hv := abs_sin_le_abs.trans
    ((abs_of_nonneg (tilt_bound hp).1).trans_le (tilt_bound hp).2)
  have hh := mul_le_mul (other_size hp ht).2 hv (abs_nonneg _) (by norm_num)
  linarith only [hh,hx.1,hb,(other_size hp ht).1]

theorem profile_front (h : x ≤ meet p t) : profile p t x = front t x :=
  ite_eq_left h

theorem profile_back (hp : Small p) (ht : t ∈ range p j)
    (h : meet p t ≤ x) : profile p t x = back p t x := by
  rcases h.eq_or_lt with rfl|h
  · exact (profile_front le_rfl).trans (contact hp ht)
  exact ite_eq_right h.not_ge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
