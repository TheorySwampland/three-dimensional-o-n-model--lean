module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Place the center of the radial slit on the initial right arc,
at chord distance twice the radius of the measurement disk. In
the opposite frame the difference of squared distances is linear
in the signed tangent up to a quadratic chord error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Biarc Wing
open Wing.Collar (Room radius)
open Pivot (Along)
open scoped RealInnerProductSpace

structure Facing (j f : Frame) (a R : ℝ) : Prop where
  point : j.base = north
  normal : j.normal = triple 0 1 0
  order : |a| ≤ 10
  size : R ∈ Ioc (0:ℝ) (1/10^80)
  score : ∀ y, f.score a y = j.score a y
  chord : ‖f.base-j.base‖ = 2*R
  error : ‖f.base-j.base-(2*R) • f.tangent‖ ≤ 80*R^2
  upright : ‖f.normal-triple 0 1 0‖ ≤ 1/100

variable {j f : Frame} {a b R l : ℝ} {z : ℂ}

theorem facing (ha : |a| ≤ 10) (hR : R ∈ Ioc (0:ℝ) (1/10^80))
    (e : ℝ) (he : e^2 = 1) : ∃ f, f.hand = e ∧ Facing (Frame.origin e he) f a R := by
  let j := Frame.origin e he
  have hp := mul_pos two_pos hR.1
  have h : Along a (2*R) := ⟨ha.trans (by norm_num),by rw [abs_of_pos hp]; linarith only [hR.2]⟩
  let f := h.frame j
  refine ⟨f,rfl,rfl,rfl,ha,hR,?_,?_,?_,?_⟩
  · intro y
    have hs : f.pole a = j.pole a := congrArg Pivot.Support.pole (h.same j)
    rw [Frame.score,Frame.score,hs]
  · exact (h.dist j).trans (abs_of_pos hp)
  · have hh : f.base-j.base-(2*R) • f.tangent =
        f.base-(j.base+(2*R) • j.tangent) - (2*R) • (f.tangent-j.tangent) := by module
    rw [hh]
    refine (norm_sub_le ..).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    have hi := h.tangent j
    rw [abs_of_pos hp] at hi
    change ‖f.tangent-j.tangent‖ ≤ _ at hi
    have hg : ‖f.base-(j.base+(2*R) • j.tangent)‖ ≤ 7*(2*R)^2 := h.linear j
    linarith only [hg,mul_le_mul_of_nonneg_left hi hp.le,sq_nonneg R]
  have hn := h.normal j
  rw [abs_of_pos hp] at hn
  exact hn.trans (by linarith only [hR.2])

namespace Facing

variable (h : Facing j f a R)
include h

theorem north_near : ‖f.base-north‖ ≤ 1/10^40 := by
  rw [← h.point,h.chord]
  linarith only [h.size.2]

theorem radial_error (z : ℂ) :
    |radius z^2 - (4*R^2+‖stereo z-f.base‖^2+4*R*coord f (stereo z))| ≤
      160*R^2*‖stereo z-f.base‖ := by
  have hh := abs_real_inner_le_norm (f.base-j.base-(2*R) • f.tangent) (stereo z-f.base)
  have hi := hh.trans (mul_le_mul_of_nonneg_right h.error (norm_nonneg _))
  have hk : ⟪f.tangent,stereo z-f.base⟫ = coord f (stereo z) := by
    rw [inner_sub_right,f.tb,sub_zero,coord]
  rw [inner_sub_left,real_inner_smul_left,hk] at hi
  have he : stereo z-j.base = (f.base-j.base)+(stereo z-f.base) := by abel
  rw [radius,← h.point,he,norm_add_sq_real,h.chord]
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hi).1,(abs_le.mp hi).2])

theorem ahead (hd : ‖stereo z-f.base‖ ≤ R) (ht : coord f (stereo z) < -l)
    (hl : l ∈ Ioc (0:ℝ) (R/4)) (hv : ‖stereo z-f.base‖ ≤ (3/2)*|coord f (stereo z)|) :
    radius z ≤ 2*R-l/2 := by
  have hp := h.size.1
  have hu := norm_nonneg (stereo z-f.base)
  rw [abs_of_neg (ht.trans (neg_neg_of_pos hl.1))] at hv
  rw [← sq_le_sq₀ (show 0 ≤ radius z from norm_nonneg _)
    (by linarith only [hl.2,hp])]
  linarith only [(abs_le.mp (h.radial_error z)).2,mul_le_mul_of_nonneg_right hd hu,
    mul_le_mul_of_nonneg_left hv hp.le,mul_le_mul_of_nonneg_left ht.le hp.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.size.2 hp.le) hu,
    mul_nonneg hp.le hu,mul_nonneg hp.le hl.1.le,sq_nonneg l]

theorem behind (ht : 0 ≤ coord f (stereo z)) (hv : ‖stereo z-f.base‖ ≤ 3*|coord f (stereo z)|) :
    2*R ≤ radius z := by
  have hp := h.size.1
  have hu := norm_nonneg (stereo z-f.base)
  rw [abs_of_nonneg ht] at hv
  rw [← sq_le_sq₀ (by positivity : 0 ≤ 2*R) (show 0 ≤ radius z from norm_nonneg _)]
  linarith only [(abs_le.mp (h.radial_error z)).1,sq_nonneg ‖stereo z-f.base‖,
    mul_le_mul_of_nonneg_left hv hp.le,mul_nonneg hp.le hu,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.size.2 hp.le) hu]

end Facing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
