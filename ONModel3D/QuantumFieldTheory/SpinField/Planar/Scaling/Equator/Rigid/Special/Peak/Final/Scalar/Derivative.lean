module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Scalar.Direction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The two partial derivatives of the pressure term,
including its moving density factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Scalar

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

def change (F : Frame) (w : Window) (t s u v : ℝ) :=
  derivative F w.u (Single.window w 0) (Single.length t s 0) (velocity t s u v 0)

def slope (F : Frame) (w : Window) (t s : ℝ) :=
  exp (3*t) * (change F w t s 0 1 * s⁻¹)

def rate (F : Frame) (w : Window) (t s : ℝ) :=
  3 * Seam.P F w t s + exp (3*t)*change F w t s 1 0

theorem window (hw : 0 < w.f) :
    Continuous (Single.window w 0) ∧ HasCompactSupport (Single.window w 0) := by
  have he : Single.window w 0 = cut w.f := by ext x; simp [Single.window]
  rw [he]
  exact ⟨(cut_smooth _).continuous,cut_compact hw⟩

variable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hw : 0 < w.f) (t : ℝ) (hs : 0 < s)

include hν hρ hA hw hs

theorem along (u v : ℝ) :
    HasDerivAt (fun r => Single.one F w (t+r*u) (s*exp (r*v)) 0)
      (change F w t s u v) 0 := by
  have h := path hν hρ hA (window hw).1 (window hw).2 (path_length t hs u v) w.u
  have he : move t s u v 0 = Single.length t s 0 := by simp [move]
  rw [he] at h
  exact h

theorem time_derivative :
    HasDerivAt (fun r => Seam.P F w r s) (rate F w t s) t := by
  have h₀ := along hν hρ hA hw t hs 1 0
  have h : HasDerivAt (fun r => Single.one F w r s 0) (change F w t s 1 0) t := by
    simpa only [Function.comp_def,mul_one,mul_zero,exp_zero,show ∀ r : ℝ, t+(r-t) = r from fun r => by ring]
      using h₀.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  refine ((((hasDerivAt_id' t).const_mul 3).exp).mul h).congr_deriv ?_
  unfold rate Seam.P
  ring

theorem curvature_derivative :
    HasDerivAt (Seam.P F w t) (slope F w t s) s := by
  have h₀ := along hν hρ hA hw t hs 0 1
  have h₁ := ((hasDerivAt_id' s).log hs.ne').sub_const (log s)
  have h := (h₀.comp_of_eq s h₁ (sub_self (log s)).symm).const_mul (exp (3*t))
  refine (h.congr_deriv (by simp only [slope,one_div])).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with r hr
  simp only [Function.comp_def,Seam.P,mul_zero,add_zero,mul_one,exp_sub,exp_log hr,exp_log hs]
  rw [show s*(r/s) = r by field_simp]

end Scalar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
