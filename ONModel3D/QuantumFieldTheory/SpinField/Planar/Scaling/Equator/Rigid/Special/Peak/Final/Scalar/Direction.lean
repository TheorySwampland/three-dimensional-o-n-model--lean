module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Scalar.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Factor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Vary time and log curvature simultaneously. The point
at the origin is fixed and the relative length changes by a
constant for the radial dilation. -/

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

open Source (quadratic)

def direction (t s : ℝ) (y : Point 2) :=
  Q s (exp (-t) • y) / D s (exp (-t) • y)

def move (t s u v r : ℝ) :=
  Single.length (t+r*u) (s*exp (r*v)) 0

def velocity (t s u v r : ℝ) (y : Point 2) :=
  u + (v-2*u) * direction (t+r*u) (s*exp (r*v)) y

variable {A : Type*} [TopologicalSpace A]

theorem continuous_length {l σ : A → ℝ} (hl : Continuous l) (hσ : Continuous σ)
    (hp : ∀ a, 0 ≤ σ a) :
    Continuous (Function.uncurry (fun a => Single.length (l a) (σ a) 0)) ∧
    Continuous (Function.uncurry (fun a => direction (l a) (σ a))) := by
  have hy : Continuous (fun a : A × Point 2 => exp (-l a.1) • a.2) :=
    (hl.comp continuous_fst).neg.rexp.smul continuous_snd
  have hq : Continuous (fun a : A × Point 2 => Q (σ a.1) (exp (-l a.1) • a.2)) :=
    (hσ.comp continuous_fst).mul
      ((Equator.Quiet.Sphere.smooth_radius.continuous.div_const _).comp hy)
  have hd : Continuous (fun a : A × Point 2 => D (σ a.1) (exp (-l a.1) • a.2)) :=
    continuous_const.add hq
  have hn (a : A × Point 2) : D (σ a.1) (exp (-l a.1) • a.2) ≠ 0 :=
    (D_pos (hp _) _).ne'
  refine ⟨?_,hq.div hd hn⟩
  change Continuous (fun a : A × Point 2 => l a.1 + log (D (σ a.1) (exp (-l a.1) • (a.2+0))))
  simp only [add_zero]
  exact (hl.comp continuous_fst).add (hd.log hn)

theorem quadratic_motion (t s u v r : ℝ) (y : Point 2) :
    Q (s*exp (r*v)) (exp (-(t+r*u)) • y) =
      exp (r*(v-2*u))*Q s (exp (-t) • y) := by
  unfold Q
  rw [quadratic_smul,quadratic_smul,show -(t+r*u) = -t + -(r*u) by ring,exp_add,show r*(v-2*u) = r*v + (-(r*u)+ -(r*u))
    by ring,exp_add,exp_add]
  ring

theorem path_length (t : ℝ) (hs : 0 < s) (u v : ℝ) :
    Length.Path (move t s u v) (velocity t s u v) := by
  obtain ⟨h₁,h₂⟩ := continuous_length (l := fun r : ℝ => t+r*u)
    (σ := fun r => s*exp (r*v)) (by fun_prop) (by fun_prop) (fun _ => by positivity)
  refine ⟨h₁,continuous_const.add (continuous_const.mul h₂),fun r y => ?_⟩
  have hp : 0 < D (s*exp (r*v)) (exp (-(t+r*u)) • y) := D_pos (by positivity) _
  have hq : HasDerivAt (fun r => D (s*exp (r*v)) (exp (-(t+r*u)) • y))
      ((v-2*u)*Q (s*exp (r*v)) (exp (-(t+r*u)) • y)) r := by
    simp only [D,quadratic_motion]
    refine (((((hasDerivAt_id' r).mul_const (v-2*u)).exp).mul_const
      (Q s (exp (-t) • y))).const_add 1).congr_deriv ?_
    ring
  simp only [move,Single.length,add_zero]
  refine ((((hasDerivAt_id' r).mul_const u).const_add t).add (hq.log hp.ne')).congr_deriv ?_
  unfold velocity direction
  ring

end Scalar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
