module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Definition

/-! Supply the moving reference disk together with the two
identified contacts and strict nesting on the whole radial interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Set Metric
open Latitude (widths)

structure Chart where
  center : ℝ → ℂ
  radius : ℝ → ℝ
  start : ℝ → ℂ
  finish : ℝ → ℂ

def Chart.disk (g : Chart) (r : ℝ) := ball (g.center r) (g.radius r)

structure Sweep (C h : ℝ) (X Y : ℝ → Set ℂ) (g : Chart) : Prop where
  left : Sheet X
  right : Sheet Y
  center : Steady C g.center
  start : Steady C g.start
  finish : Steady C g.finish
  radius : Steady C g.radius
  nested : ∀ r ∈ widths, ∀ s ∈ widths, r < s → closure (g.disk r) ⊆ g.disk s
  rim : ∀ r ∈ widths, Rim C h (g.center r) (g.start r) (g.finish r) (g.radius r) (X r) (Y r)
  later : ∀ r ∈ widths, ∀ s ∈ widths, ∀ x ∈ X r ∪ Y r,
    r + C*h*reach (g.start r) (g.finish r) x < s → x ∈ X s ∩ Y s

theorem Sweep.opposite {C h : ℝ} {X Y : ℝ → Set ℂ} {g : Chart} (hs : Sweep C h X Y g) :
    Opposite C h X Y :=
  ⟨hs.left,hs.right,g.center,g.start,g.finish,g.radius,hs.center,hs.start,hs.finish,
    hs.radius,hs.rim,hs.later⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
