module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Endpoints
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Lattice

/-! Finite pin geometry and the comparison needed on a pair of bond tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm

open StatisticalMechanics PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Arm (BondState)
open NonGaussian (betaChi)

/-- Observed regions, test supports and their two interfaces in the ambient lattice. -/
structure Diagram (Λ A B U V I O : Finset Site) : Prop where
  left : A ⊆ Λ
  right : B ⊆ Λ
  inner : U ⊆ A
  outer : V ⊆ B
  src : I ⊆ A
  dst : O ⊆ B
  src_ne : I.Nonempty
  dst_ne : O.Nonempty
  disjoint : Disjoint A B
  sep : Separate (region Λ A) (region Λ B) (Angle.start Λ) (Angle.stop Λ) (fun _ => betaChi)
  edge_left : Stress.Fixed.Gap.Arm.Uncolored.Boundary (region Λ A)
    (Angle.start Λ) (Angle.stop Λ) (fun _ => betaChi) (region Λ I)
  edge_right : Stress.Fixed.Gap.Arm.Uncolored.Boundary (region Λ B)
    (Angle.start Λ) (Angle.stop Λ) (fun _ => betaChi) (region Λ O)

def Estimate : Prop :=
  ∀ (Λ A B U V I O : Finset Site), Diagram Λ A B U V I O →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 16 →
      let W := graphWeight (Angle.start Λ) (Angle.stop Λ) (fun _ => betaChi)
      Orbit (region Λ A) (region Λ B) W δ → Orbit (region Λ B) (region Λ A) W δ →
      Angle.UniformCross Λ A B δ →
      let μ := XY.freeLaw betaChi Λ
      ∀ (u : BondState A) (v : BondState B),
        coupled μ u v (fun _ _ => 1) ≤ 2 * separate μ u v (fun _ _ => 1) ∧
        (¬ Bad U I u → ¬ Bad V O v →
          ∀ F : Shift.Pair, Shift.Test U V F → (∀ σ τ, 0 ≤ F σ τ) →
            |coupled μ u v F - separate μ u v F| ≤
              64 * δ ^ 2 * separate μ u v F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
