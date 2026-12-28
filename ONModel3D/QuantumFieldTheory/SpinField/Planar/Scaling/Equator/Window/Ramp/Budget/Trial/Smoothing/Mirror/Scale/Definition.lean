module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Mirror.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Lattice

/-! Two local rotation bounds and the uniform estimate for the records inside two cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Plan.Scale (State Growth)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Arm Stress.Fixed.Construction.WallGate

def Rotates (S T Λ : Finset Site) (L : ℝ) : Prop :=
  ∀ (o : ↥Λ) (a b : ↥Λ → Circle) (z : Circle),
    Affinity.even (region Λ S) (region Λ T) (induced betaChi o Λ) a (fun i => z * b i) ≤
    Real.exp L * Affinity.even (region Λ S) (region Λ T) (induced betaChi o Λ) a b

def RotationBound : Prop :=
  ∀ (S T D E Λ : Finset Site), S ⊆ D → T ⊆ E →
    neighborhood D ⊆ Λ → neighborhood E ⊆ Λ → Disjoint (neighborhood D) E →
    Disjoint (neighborhood E) D → Relay.tau S D 1 ≤ 1/8 → Relay.tau T E 1 ≤ 1/8 →
    Rotates S T Λ (256 * Relay.tau S D 2 * Relay.tau T E 2)

def Moment (Λ : Finset Site) (r R : ℕ) (x : Site) (M : ℝ) : Prop :=
  (∑ ω : BondState (move x (box R)),
    M ^ Tail.count (move x (box r)) (move x (cubeWall R)) ω *
      ∫ σ, kernel ω σ ∂(XY.freeLaw betaChi Λ).toMeasure) ≤ 2

def Records (ν : State) (M A : ℝ) : Prop :=
  ∀ (r R : ℕ) (x : Site) (Λ : Finset Site), 1 ≤ r → r < R →
    let S := move (0 : Site) (box R)
    let T := move x (box R)
    S ⊆ Λ → T ⊆ Λ → Disjoint (neighborhood S) T → Disjoint (neighborhood T) S →
    Moment Λ r R 0 M → Moment Λ r R x M →
    ∀ L : ℝ, 0 ≤ L → L ≤ 1 → Rotates S T Λ L → Rotates T S Λ L →
    ∀ {ι : Type} [Fintype ι] (X Y : ι → Observable), Smoothing.Spacing.Family ν r X →
    (∀ i, Continuous (Y i)) → (∀ i, DependsOn (Y i) (move x (box r) : Set Site)) →
    (∀ i σ, Y i (rotateConfig (XY.spinMul (-1)) σ) = Y i σ) →
    (∀ σ, ∑ i, |Y i σ| ≤ 2) →
    let μ := (XY.freeLaw betaChi Λ).toMeasure
    (∑ i, Real.sqrt |(∫ σ, X i σ * Y i σ ∂μ) -
      (∫ σ, X i σ ∂μ) * (∫ σ, Y i σ ∂μ)|) ≤ A * Real.sqrt L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale
end
