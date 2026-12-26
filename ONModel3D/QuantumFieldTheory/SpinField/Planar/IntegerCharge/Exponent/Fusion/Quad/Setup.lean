module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Setup

/-! Signed four-point readings on the complement of the opposite-sign
diagonals. Set the auxiliary function to zero when a same-sign pair is
repeated. Only separated values are used to read the magnetic field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad

open Critical Critical.Interaction Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

structure Data (ν : State) (S : LatticeFamily) (z : UnitFn) (μ : FieldLaw 2)
    (Δ α : ℝ) : Prop extends Magnetic ν S z μ Δ where
  pos : 0 < α
  dim : 2 * Δ + α ≤ 3/2
  fusion : FusionBounds μ α
  fixed : Log.Fixed (Log.excess ν) α

def d (x y : Point 2) := radius (x-y)

def Cross (x y u v : Point 2) := x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v

def Range (r : ℝ) (x y : Point 2) := r/2 ≤ d x y ∧ d x y ≤ 4*r

def Span (r : ℝ) (x y u v : Point 2) :=
  Range r x u ∧ Range r x v ∧ Range r y u ∧ Range r y v

open Classical in
def F (ν : State) (z : UnitFn) (x y u v : Point 2) : ℝ :=
  if x = y ∨ u = v then 0 else Cloud.joint ν z [x,y] [u,v]

def site (j : ℕ) : Point 2 → Site := Harmonic.Spatial.index (j+3)

def four (ν : State) (z : UnitFn) (j : ℕ) (x y u v : Point 2) : ℝ :=
  (z (Sample.step j)).val ^ 4 *
    Split.U ν (site j x) (site j y) (site j u) (site j v)

def row (ν : State) (z : UnitFn) (j : ℕ) (x u : Point 2) : ℝ :=
  (z (Sample.step j)).val ^ 2 * twoPoint ν (site j x - site j u)

def Size (ν : State) (α C : ℝ) (m : ℕ) (x y : Point 2) : Prop :=
  5 ≤ m ∧ ∀ᶠ j : ℕ in atTop,
    ‖site j x - site j y‖ ≤ (2:ℝ)^(j-m) ∧
    Split.rate ν j / Split.rate ν (j-m) ≤ C * d x y ^ α

def Narrow (ν : State) (z : UnitFn) (α C : ℝ) : Prop :=
  ∀ {x y u v : Point 2}, Span 1 x y u v → d u v ≤ 1/1024 →
    F ν z x y u v ≤ C * d u v ^ α ∧
    (d x y ≤ 1/1024 → F ν z x y u v ≤ C * d u v ^ α * d x y ^ α)

def Standard (ν : State) (z : UnitFn) (α C : ℝ) : Prop :=
  ∀ {x y u v : Point 2}, Span 1 x y u v →
    F ν z x y u v ≤ C * d x y ^ α * d u v ^ α

def D (ν : State) (z : UnitFn) (Δ : ℝ) (x y u v : Point 2) : ℝ :=
  F ν z x y u v / (powerKernel Δ x u * powerKernel Δ x v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad
end
