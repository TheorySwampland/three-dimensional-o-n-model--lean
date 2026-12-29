module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Bond

/-! Separated mixed critical words on two meshes. The observable uses
the full oriented thermal table, including the minus sign in its
definition. The empty magnetic word covers pure thermal moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Dose.Forest (thermal)
open scoped Topology

variable {u v : ℕ → ℕ} {k n : ℕ}

def marks (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (x : ℕ → Fin n → LatticeBond)
    (Y : Config 2 n) (j : Fin n → Fin 3) : Prop :=
  (∀ i l, (x i l).2 = j l) ∧
    Tendsto (fun i l => Stress.position (reciprocal (u i) (hu i)) (x i l).1) atTop (𝓝 Y)

def mixed (ν : State) (S : LatticeFamily) (p : RealTest)
    (M R : ℕ) (hr : 0 < R) (X : Config 2 (k+k)) (x : Fin n → LatticeBond) : ℝ :=
  ∫ σ, (∏ i, thermal ν (Unit.T ν) (M+1) R (x i) σ) * insertion ν S p R hr X σ ∂ν.toMeasure

def Separated (ν : State) (S : LatticeFamily) (p : RealTest)
    (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (v : ℕ → ℕ) (hv : ∀ i, 0 < v i) : Prop :=
  ∀ (M k : ℕ) (X : Config 2 (k+k)), Function.Injective X → (∀ i, ‖X i‖ < 1) →
    ∀ (n : ℕ) (Y : Config 2 n), Function.Injective Y → (∀ i l, Y i ≠ X l) →
    (∀ i, ‖Y i‖ ≠ (M:ℝ)+1) → ∀ j : Fin n → Fin 3, ∃ c : ℝ,
      (∀ x, marks u hu x Y j →
        Tendsto (fun i => mixed ν S p M (u i) (hu i) X (x i)) atTop (𝓝 c)) ∧
      (∀ x, marks v hv x Y j →
        Tendsto (fun i => mixed ν S p M (v i) (hv i) X (x i)) atTop (𝓝 c))

def Input (ν : State) (S : LatticeFamily) (p : RealTest) (Q : FieldLaw 2) : Prop :=
  ∀ (u v : ℕ → ℕ), StrictMono u → StrictMono v →
    ∀ (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i),
    HasFieldLimit atTop (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hu i))) Q →
    HasFieldLimit atTop (fun i => law ν S (probeUnit ν S p) (reciprocal (v i) (hv i))) Q →
    ∃ j l : ℕ → ℕ, StrictMono j ∧ StrictMono l ∧
      Separated ν S p (u ∘ j) (fun i => hu (j i)) (v ∘ l) (fun i => hv (l i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
