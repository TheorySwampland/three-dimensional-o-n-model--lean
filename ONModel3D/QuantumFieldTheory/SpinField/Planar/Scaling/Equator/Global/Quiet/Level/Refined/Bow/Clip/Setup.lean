module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Hybrid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Stretch
import Mathlib.Tactic.Linarith

/-! Uniform geometric parameters for clipping a pair. The
unscaled chart is used everywhere except in the shoulder and in the
radial inclusion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Metric Set Real
open Latitude (widths belt)
open Bow.Fan (Sheet Chart Sweep Joint reach)
open Edge (deep shallow)

structure Setup (C θ β w l : ℝ) (g : Chart) (X Y : ℝ → Set ℂ) : Prop where
  cost : 10000000 ≤ C
  base : θ ∈ belt
  active : β ∈ Ioc 0 w
  short : 100*C*w ≤ l
  small : l ≤ 1/100
  sweep : Sweep 50000 β X Y g
  joint : Joint C θ w l g X Y
  radius : ∀ r ∈ widths, ‖g.center r‖ ≤ 1/100 ∧ g.radius r ≤ 1/2

structure Original (X Y S : ℝ → Set ℂ) : Prop where
  sheet : Sheet S
  inside : ∀ r ∈ widths, S r ⊆ X r ∪ Y r
  includes : ∀ r ∈ widths, X r ∩ Y r ⊆ S r
  boundary : ∀ r ∈ widths, frontier (S r) ⊆ frontier (X r) ∪ frontier (Y r)

def Fits (w : ℝ) (g : Chart) (X Y S V : ℝ → Set ℂ) :=
  ∀ r ∈ widths, Hybrid (X r) (Y r) (g.disk r) (S r) (g.start r) (g.finish r)
    (deep 50000 w r) (shallow 50000 w r) (V r)

variable {C θ β w l r : ℝ} {g : Chart} {X Y S V : ℝ → Set ℂ}

namespace Setup

theorem tiny (e : Setup C θ β w l g X Y) : w ∈ Ioc 0 (1/1000000000) := by
  have hp := e.active.1.trans_le e.active.2
  exact ⟨hp,by linarith only [e.small,e.short,mul_le_mul_of_nonneg_right e.cost hp.le]⟩

theorem ends (e : Setup C θ β w l g X Y) (hr : r ∈ widths) :
    ‖g.start r‖ ≤ 2/3 ∧ ‖g.finish r‖ ≤ 2/3 := by
  have h := e.sweep.rim r hr
  have hs := e.radius r hr
  constructor
  · have hh := dist_triangle (g.start r) (g.center r) 0
    rw [dist_zero_right,dist_zero_right,h.start] at hh
    linarith only [hh,hs]
  have hh := dist_triangle (g.finish r) (g.center r) 0
  rw [dist_zero_right,dist_zero_right,h.finish] at hh
  linarith only [hh,hs]

theorem cutters (e : Setup C θ β w l g X Y) (hr : r ∈ widths) :
    Cutters w (g.start r) (g.finish r) (deep 50000 w r) (shallow 50000 w r) := by
  obtain ⟨ha,hb⟩ := e.ends hr
  obtain ⟨h₁,h₂,h₃⟩ := Edge.radii e.tiny.1 50000 r
  exact ⟨by linarith only [ha],by linarith only [hb],
    by linarith only [e.joint.separation r hr,e.short,
      mul_le_mul_of_nonneg_right e.cost e.tiny.1.le,e.tiny.1],
    ⟨e.tiny.1,by linarith only [e.tiny.2]⟩,h₁,h₂,h₃⟩

theorem rim (e : Setup C θ β w l g X Y) (h : Fits w g X Y S V) (hr : r ∈ widths) :
    Terminal.Rim 16 C w (V r) :=
  Clip.rim (by linarith only [e.cost]) (e.cutters hr) (e.joint.support r hr)
    (h r hr).opened (h r hr).boundary

end Setup

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
