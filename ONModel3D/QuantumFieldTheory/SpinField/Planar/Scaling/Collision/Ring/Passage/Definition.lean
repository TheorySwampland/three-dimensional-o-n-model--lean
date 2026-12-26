module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Gauge.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Definition

/-! The parameter u pays for any inner negative leg. A leg connected
to the exterior instead pays at scale δ, even if the two copies share
a position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open NonGaussian Replica
open Free (Dose Legs)
open Harmonic.Spatial (point)

variable {K : Type}

structure Passage (n : ℕ) (r : K → ℝ) (D : K → Zone) (b : Site → ℝ) (δ u : ℝ)
    (P N : Legs) (X Y : List Site) : Prop where
  front : Front n r D b (P ++ Gate.pack X) (N ++ Gate.pack Y)
  size : ∀ j ∈ Y, u ≤ b j
  leg : ∀ i ∈ P, i.1 = true → ∀ j ∈ Y, δ/4 ≤ dist (point n i.2) (point n j)
  field : ∀ k, ∀ x ∈ (D k).region, ∀ j ∈ Y, δ/4 ≤ dist x (point n j)

def toll (d : ℕ) (T Δ δ u : ℝ) (m l q : ℕ) :=
  Gate.expense d T (32 * factor Δ δ) 32 (32 * factor Δ u) m l q

def tollAt (d : ℕ) (T : ℝ) (Γ : Gauge) (δ u : ℝ) (m l q : ℕ) :=
  Gate.expense d T (32 * Γ.rate δ) 32 (32 * Γ.rate u) m l q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
end
