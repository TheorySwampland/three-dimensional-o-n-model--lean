module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Error
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The envelopes have second order contact at each fixed endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart

variable {p x t u : ℝ} {j : End}

theorem zero (hp : Small p) (ht : t ∈ range p j) :
    profile p t 0 = 0 ∧ slope p t 0 = 0 := by
  have hx := (meet_mem hp ht).1.le
  rw [profile_front hx,front,pin_zero (hp.positive ht).ne' (by simp),slope,ite_eq_left hx]
  simp [tangent,grade]

theorem last (hp : Small p) (ht : t ∈ range p j) :
    profile p t (2*p) = -depth p ∧ slope p t (2*p) = -tan (tilt p) := by
  have hx := (meet_mem hp ht).2
  have hc : 0 < cos (tilt p) := by linarith only [tilt_min hp]
  have hs := back_ne hp ht
  rw [profile_back hp ht hx.le,back,sub_self,pin_zero hs hc.le,slope,ite_eq_right hx.not_ge,
    tangent,grade,sub_self,zero_add,lift_angle hs hc.le,tan_eq_sin_div_cos]
  exact ⟨zero_sub _,by field_simp⟩

theorem height (hp : Small p) (hb : p ≤ 1/100000) (ht : t ∈ range p j)
    (hx : x ∈ Icc 0 (2*p)) : |profile p t x| ≤ 2*p := by
  have h := remainder hp hb ht (left_mem_Icc.mpr (hx.1.trans hx.2)) hx
  rw [(zero hp ht).1,(zero hp ht).2,zero_mul,sub_zero,sub_zero,sub_zero] at h
  have hh := pow_le_pow_left₀ hx.1 hx.2 2
  linarith only [h,hh,mul_le_mul_of_nonneg_left hb hp.pos.le,hp.pos]

theorem width (hp : Small p) (hb : p ≤ 1/100000)
    (ht : t ∈ range p j) (hu : u ∈ range p j) (hx : x ∈ Icc 0 (2*p)) :
    profile p u x - profile p t x ≤ 80 * min x (2*p-x)^2 := by
  rcases le_total x (2*p-x) with he|he
  · rw [min_eq_left he]
    have hh := left_mem_Icc.mpr (hx.1.trans hx.2)
    have h₁ := (abs_le.mp (remainder hp hb ht hh hx)).1
    have h₂ := (abs_le.mp (remainder hp hb hu hh hx)).2
    rw [(zero hp ht).1,(zero hp ht).2] at h₁
    rw [(zero hp hu).1,(zero hp hu).2] at h₂
    linarith only [h₁,h₂]
  rw [min_eq_right he]
  have hh := right_mem_Icc.mpr (hx.1.trans hx.2)
  have h₁ := (abs_le.mp (remainder hp hb ht hh hx)).1
  have h₂ := (abs_le.mp (remainder hp hb hu hh hx)).2
  rw [(last hp ht).1,(last hp ht).2] at h₁
  rw [(last hp hu).1,(last hp hu).2] at h₂
  linarith only [h₁,h₂]

theorem ordered_profile (hp : Small p) (hb : p ≤ 1/100000)
    (ht : t ∈ range p j) (hu : u ∈ range p j) (htu : t ≤ u) (hx : x ∈ Icc 0 (2*p)) :
    profile p t x ≤ profile p u x := by
  rcases hx.1.eq_or_lt with h|h₁
  · rw [← h,(zero hp ht).1,(zero hp hu).1]
  rcases hx.2.eq_or_lt with h|h₂
  · rw [h,(last hp ht).1,(last hp hu).1]
  exact (strict_profile hp hb j ⟨h₁,h₂⟩).monotoneOn ht hu htu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
