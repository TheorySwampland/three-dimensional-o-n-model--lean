module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Ranked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Polar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Divisibility
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Opposite

/-! Two disjoint positive sampling windows close to the tip. The
endpoint distances are fixed before choosing the much smaller gap
between the windows. All readings use the remote negative unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak

open QFTInfra.Foundation
open Collision.Ring (factor window)
open Pole (tip remote)
open List (replicate)
open Cloud (joint)

structure Windows where
  f : Point 2
  g : Point 2
  r : ℝ
  pos : 0 < r
  small : r ≤ 1/32
  safe : ∀ x ∈ (window f r).region ∪ (window g r).region,
    4*r ≤ x 0 ∧ x 0 ≤ 1-4*r ∧ ‖x‖ ≤ 2
  apart : ∀ x ∈ (window f r).region, ∀ y ∈ (window g r).region, 4*r ≤ dist x y

abbrev Windows.first (W : Windows) := window W.f W.r
abbrev Windows.second (W : Windows) := window W.g W.r

def expense (d : ℕ) (B : ℝ) :=
  ((d+2).factorial : ℝ) * 16^d * B^2

structure Strong (W : Windows) (Δ b B : ℝ) (d : ℕ) : Prop where
  pos : 0 < B
  bound : ∀ x ∈ W.first.region ∪ W.second.region,
    powerKernel Δ 0 x ≤ B ∧ powerKernel Δ tip x ≤ B ∧
      1 ≤ b * powerKernel Δ tip x - (d : ℝ) * b * powerKernel Δ 0 x
  price : ∀ x ∈ W.first.region, ∀ y ∈ W.second.region,
    3 + 2*b*expense d B ≤
      8 / (d : ℝ) * (b * powerKernel Δ x y) - 8 * ((d : ℝ) * b * B)^2

def allocation (d i : ℕ) := replicate i (0 : Point 2) ++ replicate (d-i) tip

def table (ν : State) (z : UnitFn) (Δ R : ℝ) (x y : Point 2) :=
  Pole.ranked ν z Δ R 1 ![0,tip,x] (0 : Fin 3) y

def mark (ν : State) (z : UnitFn) (Δ R : ℝ) (d : ℕ) (x y : Point 2) (i : ℕ) :=
  joint ν z (allocation d i ++ [x]) (y :: replicate d (remote R)) / factor Δ R ^ d

def same (ν : State) (z : UnitFn) (Δ R : ℝ) (d : ℕ) (x y : Point 2) :=
  joint ν z (replicate (d-2) tip ++ [x,y]) (replicate d (remote R)) / factor Δ R ^ d *
  (joint ν z ([0,0] ++ replicate d tip) ([x,y] ++ replicate d (remote R)) / factor Δ R ^ d)

def response (ν : State) (z : UnitFn) (Δ R : ℝ) (d : ℕ) (x y : Point 2) :=
  Top.opposite (mark ν z Δ R d x y) (mark ν z Δ R d y x) - 2 * same ν z Δ R d x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak
end
