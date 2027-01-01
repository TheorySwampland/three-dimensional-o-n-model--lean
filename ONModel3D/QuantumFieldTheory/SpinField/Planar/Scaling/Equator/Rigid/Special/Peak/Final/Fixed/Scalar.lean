module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Fixed.Seam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform pressure estimates on the working band
follow from the larger endpoint band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Peak Peak.Curvature Peak.Exchange
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame)
open Seam (Priced)
open scoped Topology

namespace Fixed

variable {f g : ℝ → ℝ} {C D x y a : ℝ}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {γ : ℝ}

variable {z : Sample}

structure Regular (x C : ℝ) (F : Frame) (w : Window) : Prop where
  scalar : Joint x (pressure F w)
  slope : Joint x (Scalar.slope F w)
  smooth : ∀ t ∈ Ioc (0:ℝ) 1, Smooth x (pressure F w t) (Scalar.slope F w t)
  control : ∀ t ∈ Ioc (0:ℝ) 1, Controlled C x (pressure F w t)

theorem regular_pressure (hz : s.Valid z) (hn : s.threshold ≤ z.depth)
    (hc : 1 ≤ C) (hp' : ScalarPrice s r γ C z)
    (hy : C*(s.R.K+2) ≤ D) (he : 4 ≤ exp (γ*s.depth z.L z.R z.j)) :
    Regular (γ*s.depth z.L z.R z.j) D (s.frame r z.L z.R z.j) (s.window r z.L z.R z.j) := by
  have hρ : 0 < (s.frame r z.L z.R z.j).ρ := pow_pos (exp_pos _) 2
  have hw : 0 < (s.window r z.L z.R z.j).f := exp_pos _
  obtain ⟨hm,_,hA⟩ := Scene.interior hz hn
  let x := γ*s.depth z.L z.R z.j
  have hx : 0 ≤ x := one_le_exp_iff.mp (by unfold x; linarith only [he])
  obtain ⟨h₁,h₂⟩ := joint hν hρ hA hw x
  refine ⟨h₁,h₂,fun _ ht => smooth hν hρ hA hw x ht,fun t ht => ?_⟩
  have hle : x ≤ 2*x := by linarith only [hx]
  have h₃ : 2 ≤ exp x := by unfold x; linarith only [he]
  have h₄ := (mul_le_mul_of_nonneg_left (Rate.size_upper hz hm)
    (zero_le_one.trans hc)).trans hy
  exact Equator.Quiet.Profile.controlled_shrink
    (control (hp' t (Ioc_subset_Icc_self ht)) h₄
      (h₃.trans (exp_le_exp.mpr hle)) (positive_P hν hρ hA hw t)) hle h₃

end Fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
