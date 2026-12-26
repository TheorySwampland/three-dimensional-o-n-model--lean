module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Tags
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect.Mirror

/-! The same signed product can be tested either against the reconstructed
real kernels or against a lattice representative of each position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise

open Critical Critical.Interaction Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open Basic
open scoped Topology ComplexConjugate

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

open Harmonic StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

def eval (u : Marks) (f : Point 2 → ℂ) : ℂ :=
  (u.1.map f).prod * conj (u.2.map f).prod

def probe {n : ℕ} (p : Fin n → Sign) (f : Fin n → RealTest) (ω : Field 2) :=
  ∏ i, (p i).eval (magnetic ω (f i))

def factor (q : Sign) : Fin 2 → ℂ := ![1, q.eval Complex.I]

def color {n : ℕ} (p : Fin n → Sign) (l : Fin n → Fin 2) := ∏ i, factor (p i) (l i)

def combine (D : Critical.Interaction.Kernel 2) {n : ℕ} (p : Fin n → Sign) (x : Config 2 n) :=
  ∑ l : Fin n → Fin 2, color p l * D n l x

def theta : Point 2 → Point 2 := QFTInfra.OsterwalderSchraderAxiom.timeReflection 2

def flip (σ : SpinConfiguration 2) : SpinConfiguration 2 := σ ∘ axisReflection 0 0

def sample (j : ℕ) (x : Point 2) : Site :=
  if 0 ≤ x 0 then Spatial.index j x else axisReflection 0 0 (Spatial.index j (theta x))

def value (z : UnitFn) (j : ℕ) (u : Marks) (σ : SpinConfiguration 2) :=
  eval u (fun x => ((z (Harmonic.Magnetic.mesh j)).val : ℂ) * (XY.point (σ (sample j x)) : ℂ))

def Above (u : Marks) := (support u).Nodup ∧ ∀ x ∈ support u, 0 < x 0

def Local (F : SpinConfiguration 2 → ℂ) : Prop :=
  Continuous F ∧ ∃ B : Set Site, B.Finite ∧ B ⊆ {x | 0 ≤ 2 * x 0} ∧
    ∀ σ τ : SpinConfiguration 2, Set.EqOn σ τ B → F σ = F τ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise
end
