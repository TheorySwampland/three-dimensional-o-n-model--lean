module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Probe

/-! # Local coordinates for forward and reflected angled insertions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator


open UniqueCFT.Entropy

/-- One insertion in an angled slab. The pose records coordinates
relative to the first angled layer. Its first coordinate is time plus
x for the lower end of the edge. -/
structure Slanted (n : ℕ) where
  probe : Probe n
  pose : Pose
  rev : Bool
  late : Bool
  lag : ℤ

def wide (T : ℕ+) : ℕ+ := ⟨2*T.val,Nat.mul_pos (by decide) T.pos⟩

namespace Slanted

variable {n : ℕ} {ι : Type*} (E : Slanted n)

def address (b : ℕ+) (z : Sweep.Site) : ℤ × ZMod b.val :=
  (E.pose.atSite z 0, E.pose.atSite z 1)

/-- The two centers are half a time circle apart. Overlap is prohibited
only for insertions that occupy the very same edge in that circle. -/
structure Fits (S : Finset ι) (F : ι → Slanted n) (b : ℕ+) (h R : ℕ) : Prop where
  lag : ∀ i ∈ S, |(F i).lag| ≤ 2*(R:ℤ)
  inside : ∀ i ∈ S, ∀ z ∈ (F i).probe.region,
    8*(R:ℤ) ≤ (F i).pose.atSite z 0 ∧ (F i).pose.atSite z 0 ≤ (h:ℤ)-8*R
  injective : ∀ i ∈ S, Set.InjOn ((F i).address b) ↑(F i).probe.region
  apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (F i).late = (F j).late → (F i).lag = (F j).lag →
    Disjoint ((F i).probe.region.image ((F i).address b))
      ((F j).probe.region.image ((F j).address b))

def offset (T : ℕ+) : ℤ := if E.late then T.val else 0

def center (T : ℕ+) (τ : ℤ) : ℤ :=
  τ + (if E.late then ((T.val/2:ℕ):ℤ) else 0) + E.lag

def forwardPose (T : ℕ+) (h R k : ℕ) : Pose :=
  E.pose.move (Pi.single 0 (2*(k:ℤ)*h - E.offset T - E.lag - 3*R))

def forwardCut (R : ℕ) : ℤ := E.lag + 3*R

def backwardPose (h R : ℕ) : Pose :=
  E.pose.mirrorX.move (Pi.single 0 ((h:ℤ) + E.lag - 4*R))

def backwardCut (T : ℕ+) (h R k : ℕ) : ZMod (wide T).val :=
  ((((2*(k:ℤ)+1)*h - E.offset T - E.lag + 4*R - 1 : ℤ)) : ZMod (wide T).val)

end Slanted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
