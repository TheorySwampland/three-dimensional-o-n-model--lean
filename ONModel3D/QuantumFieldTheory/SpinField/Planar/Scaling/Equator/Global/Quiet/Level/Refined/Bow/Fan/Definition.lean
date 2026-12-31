module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Register

/-! Geometry of two opposite changes. Coordinates are those of the
table before applying its physical dilation. The radial comparison uses
a time step proportional to distance from the nearer meeting point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Metric Real Set
open Latitude (widths)
open Transverse (Circles)

def reach (p q x : ℂ) := min (dist x p) (dist x q)

def direction (c x : ℂ) := ‖x-c‖⁻¹ • (x-c)

def side (c p q : ℂ) : Set ℂ :=
  {x | direction c x ∈ Edge.arc (direction c p) (direction c q)}

structure Rim (C h : ℝ) (c p q : ℂ) (ρ : ℝ) (X Y : Set ℂ) : Prop where
  center : ‖c‖ ≤ 1
  size : ρ ∈ Icc (1/20) 1
  start : dist p c = ρ
  finish : dist q c = ρ
  proper : p ≠ q
  first : X \ Y ⊆ side c p q
  second : Y \ X ⊆ (side c p q)ᶜ
  high : ∀ x ∈ X ∪ Y, dist x c - ρ ≤ C*h*reach p q x
  low : ∀ x ∉ X ∩ Y, ρ - dist x c ≤ C*h*reach p q x

def Steady {α : Type*} [MetricSpace α] (C : ℝ) (f : ℝ → α) :=
  ∀ r ∈ widths, ∀ s ∈ widths, dist (f r) (f s) ≤ C*|r-s|

structure Sheet (X : ℝ → Set ℂ) : Prop where
  open_set : ∀ r ∈ widths, IsOpen (X r)
  bounded : ∀ r ∈ widths, X r ⊆ ball 0 2
  support : ∀ r ∈ widths, Circles (frontier (X r))
  nested : ∀ r ∈ widths, ∀ s ∈ widths, r < s → closure (X r) ⊆ X s
  radial : ∀ r ∈ widths, ∀ x ∈ X r, ∀ a ∈ Icc (0:ℝ) 1, a • x ∈ X r

structure Opposite (C h : ℝ) (X Y : ℝ → Set ℂ) : Prop where
  left : Sheet X
  right : Sheet Y
  witness : ∃ (c p q : ℝ → ℂ) (ρ : ℝ → ℝ),
    Steady C c ∧ Steady C p ∧ Steady C q ∧ Steady C ρ ∧
    (∀ r ∈ widths, Rim C h (c r) (p r) (q r) (ρ r) (X r) (Y r)) ∧
    ∀ r ∈ widths, ∀ s ∈ widths, ∀ x ∈ X r ∪ Y r,
      r + C*h*reach (p r) (q r) x < s → x ∈ X s ∩ Y s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
