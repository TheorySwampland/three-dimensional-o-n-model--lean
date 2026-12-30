module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Endpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Recover the common contact and outward normal from two poles
whose curvature and pairing equations express tangency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Real Set
open scoped RealInnerProductSpace

private theorem fit {a b : ℝ} {A B : Space}
    (hne : a-b ≠ 0) (ha : ⟪A,A⟫ = 1+a^2) (hb : ⟪B,B⟫ = 1+b^2)
    (he : ⟪A,B⟫ = 1+a*b) :
    let O := (a-b)⁻¹ • (A-B)
    let N := A - a • O
    ⟪O,O⟫ = 1 ∧ ⟪N,N⟫ = 1 ∧ ⟪O,N⟫ = 0 := by
  intro O N
  have hf : ⟪B,A⟫ = 1+a*b := (real_inner_comm A B).trans he
  have h₁ : ⟪O,O⟫ = 1 := by
    simp only [O,real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,
      ha,hb,he,hf]
    field_simp
    ring
  have h₂ : ⟪O,A⟫ = a := by
    rw [show O = (a-b)⁻¹ • (A-B) from rfl,real_inner_smul_left,inner_sub_left,ha,hf]
    field_simp
    ring
  have h₃ : ⟪A,O⟫ = a := (real_inner_comm O A).trans h₂
  refine ⟨h₁,?_,?_⟩ <;>
    simp only [N,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      h₁,h₂,h₃,ha] <;> ring

namespace Frame

variable (f : Frame) {p : ℝ × ℝ} {w t : ℝ}

def contact (p : ℝ × ℝ) (w t : ℝ) :=
  ((pair w t p).1 - (pair w t p).2)⁻¹ •
    (f.rail p.1 w (-1) t - f.rail p.2 w 1 (clock p w t))

def upright (p : ℝ × ℝ) (w t : ℝ) :=
  f.rail p.1 w (-1) t - (pair w t p).1 • f.contact p w t

variable (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small)

include hp hw ht in
theorem joined :
    ⟪f.contact p w t,f.contact p w t⟫ = 1 ∧
    ⟪f.upright p w t,f.upright p w t⟫ = 1 ∧
    ⟪f.contact p w t,f.upright p w t⟫ = 0 :=
  fit (pair_ne hp hw ht) (f.rail_self hp.1 hw (by norm_num : (-1:ℝ)^2 = 1) t)
    (f.rail_self hp.2.1 hw (by norm_num : (1:ℝ)^2 = 1) _) (f.rail_pair hp hw ht)

def moved (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small) : Frame where
  base := f.contact p w t
  normal := f.upright p w t
  hand := f.hand
  bb := (f.joined hp hw ht).1
  nn := (f.joined hp hw ht).2.1
  bn := (f.joined hp hw ht).2.2
  hh := f.hh

theorem moved_left :
    (f.moved hp hw ht).pole (pair w t p).1 = f.rail p.1 w (-1) t := sub_add_cancel ..

theorem moved_right :
    (f.moved hp hw ht).pole (pair w t p).2 = f.rail p.2 w 1 (clock p w t) := by
  have he : ((pair w t p).1 - (pair w t p).2) • f.contact p w t =
      f.rail p.1 w (-1) t - f.rail p.2 w 1 (clock p w t) := smul_inv_smul₀ (pair_ne hp hw ht) _
  change f.rail p.1 w (-1) t - (pair w t p).1 • f.contact p w t +
    (pair w t p).2 • f.contact p w t = _
  refine Eq.trans (b := f.rail p.1 w (-1) t -
    ((pair w t p).1 - (pair w t p).2) • f.contact p w t) (by module) ?_
  rw [he,sub_sub_cancel]

theorem contact_start (hp : p ∈ launch) (w : ℝ) : f.contact p w 0 = f.base := by
  rw [contact,pair_zero,clock_zero,inv_smul_eq_iff₀ (gap hp)]
  unfold rail pole
  module

theorem upright_start (hp : p ∈ launch) (w : ℝ) : f.upright p w 0 = f.normal := by
  rw [upright,contact_start f hp,pair_zero,rail,zero_smul,add_zero,pole,add_sub_cancel_right]

end Frame
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end
