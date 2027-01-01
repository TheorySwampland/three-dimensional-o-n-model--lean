module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Change only the measurement unit of a fixed grid and keep every absolute site and wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

def rebase (F : Frame) (s : ℝ) : Frame where
  ν := F.ν
  t := F.t + s
  ρ := exp (-s) * F.ρ
  A := (exp s)^3 • F.A
  V := (exp s)^4 • F.V

def resize (w : Window) (s : ℝ) : Window where
  u := exp (-s) * w.u
  v := exp (-s) * w.v
  a := exp (-s) * w.a
  L := exp (-s) * w.L
  f := exp (-s) * w.f

def magnet (F : Frame) (s : ℝ) := amp F.ν F.t / amp F.ν (F.t+s)

def sourceUnit (F : Frame) (s : ℝ) := (exp s)^3 / magnet F s

theorem magnet_pos (F : Frame) (s : ℝ) : 0 < magnet F s :=
  div_pos (amp_pos ..) (amp_pos ..)

theorem sourceUnit_pos (F : Frame) (s : ℝ) : 0 < sourceUnit F s :=
  div_pos (by positivity) (magnet_pos ..)

theorem cell (F : Frame) (s : ℝ) (x : Point 2) :
    Collision.cell (spacing (F.t+s)) (exp (-s) • x) = Collision.cell (spacing F.t) x := by
  funext i
  simp only [Collision.cell,spacing,Pi.smul_apply,smul_eq_mul,neg_add,exp_add]
  congr 1
  field_simp

theorem position (F : Frame) (s : ℝ) (z : Site) :
    (rebase F s).position z = exp (-s) • F.position z := by
  funext i
  simp only [Frame.position,Count.dilation,rebase,Pi.smul_apply,smul_eq_mul,exp_add,exp_neg]
  field_simp

theorem cut_scale (s u : ℝ) (x : Point 2) :
    cut (exp (-s)*u) (exp (-s) • x) = cut u x := by
  rw [Equator.Quiet.Profile.Insertion.cut,Equator.Quiet.Profile.Insertion.cut,Stress.Geometry.radius_smul (exp_pos _).le,mul_pow,mul_pow]
  congr 2
  rw [mul_left_comm (4:ℝ)]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (exp_pos _).ne')

theorem extent (F : Frame) (s u : ℝ) :
    (rebase F s).extent (exp (-s)*u) = F.extent u := by
  simp only [Frame.extent,rebase,exp_add,exp_neg]
  rw [show (exp s)⁻¹*u*(exp F.t*exp s) = u*exp F.t by field_simp]

theorem clip (F : Frame) (s u : ℝ) (z : Site) :
    (rebase F s).clip (exp (-s)*u) z = ((exp s)^3)⁻¹ * F.clip u z := by
  rw [Frame.clip,position,cut_scale,Frame.clip]
  simp only [rebase,exp_add,mul_pow,mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
