module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Geometry

/-! Dimensions and placement of the finite cylinder used for a rectangular defect. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect

open UniqueCFT.Entropy
open Duality (Inside Outside)
open Light.Slab.Angular (edgeNeighbourhood)

/-- The ordinary period is `T`. The two angular periods use widths `d` and
`h+1`, while the defect window has width `d` and height `u`. -/
structure Layout where
  shift : Sweep.Site
  T : ℕ+
  d : ℕ+
  u : ℕ+
  b₀ : ℕ+
  s : ℕ+
  R : ℕ+
  h : ℕ
  D : ℕ
  F : ℕ
  q₁ : ℕ
  q₂ : ℕ
  R' : ℕ
  L : ℕ
  gap : ℕ
  k : ℕ
  b : ℕ

structure Layout.Fits (g : Layout) (J : ℕ) (K : ℕ → ℝ)
    (s₀ C M : ℕ) (r : ℝ) (m : ℕ) (B E : Finset Sweep.Site) : Prop where
  x_repeats : 4 ≤ g.q₁
  y_repeats : 4 ≤ g.q₂
  geometry : Light.Slab.Inner.Geometry g.T g.d g.h g.D g.F g.q₁ g.q₂ g.R'
  guard : J*m ≤ g.R'
  order_pos : 0 < m
  order_large : M ≤ m
  depth_room : 100*m < g.L
  depth_bound : g.L ≤ ⌊r*s₀⌋₊
  period : g.T.val = 8*g.L
  period_order : g.T.val ≤ C*m
  width_even : Even g.R.val
  width_large : M ≤ g.R.val
  width_x : 2*g.R.val ≤ g.d.val
  width_outer : 2*g.R.val ≤ g.s.val-g.d.val
  width_gap : 2*g.R.val ≤ g.d.val-g.gap-1
  width_short : g.R.val ≤ g.b₀.val
  width_seam : g.R.val ≤ g.gap
  width_top : g.R.val ≤ g.s.val-g.u.val
  time_scale : g.T.val ≤ C*g.R.val
  board_scale : g.s.val ≤ C*g.R.val
  gap_odd : g.gap = 2*g.k+1
  time_split : g.b+g.gap = 2*g.L
  height_split : g.u.val = g.h+1+g.b₀.val
  x_alignment : 8 ∣ g.d.val
  y_alignment : 8 ∣ g.u.val
  short_alignment : 8 ∣ g.b₀.val
  board_alignment : 8 ∣ g.s.val
  gap_fit : 0 < g.gap ∧ g.gap < g.d.val/2
  short_fit : 0 < g.b₀.val ∧ g.b₀.val < min g.d.val (min g.u.val (g.s.val-g.u.val))
  spend : K g.q₁ * ((g.b₀.val : ℝ) + g.gap) + g.R.val ≤ (m : ℝ)
  interior : ∀ z ∈ edgeNeighbourhood B,
    |2*(z 0+g.shift 0)-(g.d.val : ℤ)|+32*(g.R' : ℤ)+2 ≤ (g.D : ℤ) ∧
    |2*(z 1+g.shift 1)-(g.u.val : ℤ)|+32*(g.R' : ℤ)+2 ≤ (g.F : ℤ)
  exterior : ∀ y ∈ E, ¬ (0 ≤ y 0+g.shift 0 ∧ y 0+g.shift 0 < (g.d.val : ℤ) ∧
    0 ≤ y 1+g.shift 1 ∧ y 1+g.shift 1 < (g.u.val : ℤ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect
