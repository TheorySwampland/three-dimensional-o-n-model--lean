module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Window

/-! Only a subset of the middle of each thermal block is marked.
Every fixed look-back is tested when both endpoints are marked. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Critical Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Return (Schedule Pair)
open Collision.Fusion (Slope A)

variable {D : ℝ}

/-- History at one marked root. -/
def History (s : Schedule D) (E : Set ℕ) (α B : ℝ) : Prop :=
  ∀ᶠ k in atTop, k ∈ E → Charge.Regular (X (s.b k)) (1+α) B (2^(s.u k))

/-- The axial lower bound is needed at the marked roots alone. -/
def Axis (s : Schedule D) (E : Set ℕ) (c : ℝ) : Prop :=
  ∀ᶠ k in atTop, k ∈ E →
    c * A (XY.freeState (s.b k)) (2^(s.u k)) ≤ g (s.b k) (s.u k)

/-- The heat mesh is two steps finer than the outer reflecting box. -/
def Pairs (s : Schedule D) (E : Set ℕ) (ρ : Slope) (C : ℝ) : Prop :=
  ∀ d : ℕ, 10 ≤ d → ∀ᶠ k in atTop, k ∈ E → k-d ∈ E →
    Pair D ρ C (s.b k) (s.u k - 2 - d) (s.u k - 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
