module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin.Sector
import StressTensor.IsingIII.RadialSpin.Odd.Speed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! At energy at most two the half-turn odd orbit travels at unit
speed. Its quarter-turn thus equals its infinitesimal generator, including
at the endpoint of the energy interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Rotation

open StressTensor.Unitarity Real
open Stress.Visible.Spin (Turn Turns)
open Thermal.Dose.Leg.Rotation (cycle positive)
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →ₗ[ℝ] E} {A : Angular E} {d : ℝ}

private theorem trace (R : Turn J) (v : E) (hv : J (J v) = -v) :
    R.move (π/2) (J v) = -v := by
  let f := fun t : ℝ => cos t • R.move t v - sin t • R.move t (J v)
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have h := ((hasDerivAt_cos t).smul (R.deriv t v)).sub
      ((hasDerivAt_sin t).smul (R.deriv t (J v)))
    refine h.congr_deriv ?_
    rw [← R.commute t v,← R.commute t (J v),hv,map_neg]
    module
  have he := is_const_of_deriv_eq_zero (f := f) (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) (π/2) 0
  simpa only [f,cos_pi_div_two,sin_pi_div_two,cos_zero,sin_zero,zero_smul,one_smul,
    zero_sub,sub_zero,R.zero,neg_eq_iff_eq_neg] using he

variable [FiniteDimensional ℝ E]

theorem quarter (hp : A.Positive d) (hd : d ≤ 2)
    (R : Turn A.X) (u : E) (hu : R.move π u = -u) :
    A.X u = R.move (π/2) u := by
  have he : ‖A.X u‖ = ‖u‖ := by
    refine le_antisymm ?_ (R.half hu)
    by_cases hz : u = 0
    · rw [hz,map_zero]
    by_contra! h
    have h₀ := norm_pos_iff.mpr hz
    have hm : 1 < ‖A.X u‖ / ‖u‖ := (one_lt_div h₀).mpr h
    have hv := StressTensor.IsingIII.RadialSpin.Odd.strict_speed A hp hm.le
      (by linarith only [hm,hd]) u hz
    rw [div_mul_cancel₀ _ h₀.ne'] at hv
    exact (lt_irrefl _ hv)
  have hs := R.square A.skewX hu he
  have ht := trace R (A.X u) (by rw [hs,map_neg])
  rwa [hs,map_neg,neg_inj,eq_comm] at ht

private theorem plane (hp : A.Positive d) (hd : d ≤ 2)
    (R : Turn A.X) (x y : E) (h : R.move (π/2) x = y) (h' : R.move (π/2) y = -x) :
    A.X x = y ∧ A.X y = -x := by
  have he : π = π/2 + π/2 := by ring
  refine ⟨(quarter hp hd R x ?_).trans h,(quarter hp hd R y ?_).trans h'⟩
  · rw [he,R.add,h,h']
  rw [he,R.add,h',map_neg,h]

theorem row (hp : A.Positive d) (hd : d ≤ 2) (R : Turns A) (x y z : E)
    (hxy : R.X.move (π/2) x = y) (hyx : R.X.move (π/2) y = -x)
    (hxz : R.Y.move (π/2) x = z) (hzx : R.Y.move (π/2) z = -x)
    (hyz : R.Z.move (π/2) y = z) (hzy : R.Z.move (π/2) z = -y) :
    A.L (x,y,z) = (-2 : ℝ) • (x,y,z) := by
  obtain ⟨h₁,h₂⟩ := plane hp hd R.X x y hxy hyx
  obtain ⟨h₃,h₄⟩ := plane (positive hp) hd R.Y x z hxz hzx
  obtain ⟨h₅,h₆⟩ := plane (positive (positive hp)) hd R.Z y z hyz hzy
  change A.Y x = z at h₃
  change A.Y z = -x at h₄
  change A.Z y = z at h₅
  change A.Z z = -y at h₆
  rw [Angular.L_apply]
  simp only [h₁,h₂,h₃,h₄,h₅,h₆,Prod.smul_mk]
  exact Prod.ext (by module) (Prod.ext (by module) (by module))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Rotation
end
