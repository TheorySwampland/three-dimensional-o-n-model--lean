module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Frame

/-! One term in a finite replica expansion. Each term is an
integral of elementary tensors of two real cosine words. The two
charges on a given moving configuration may have different signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open StatisticalMechanics.PhaseDiagram
open Thermal.Infrared.Replica.Matching (charge)
open NonGaussian (twoPoint betaChi)
open NonGaussian.Dipole (corr)
open Thermal.Dose
namespace Lattice

variable {α M : ℝ} {ν : Thermal.Bond.State}

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {μ : Measure X} {ρ : Measure Y}

structure Packet (α : ℝ) {X : Type} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) where
  left : Track α X
  right : Track α X
  weight : X → ℝ
  continuous : Continuous weight
  bounded : ∃ M : ℝ, ∀ x, |weight x| ≤ M
  integrable : Integrable (fun x => left.fee x * right.fee x) μ

namespace Packet

variable (P : Packet α μ)

def atPoint (K : Kernel 2) (Δ : ℝ) (x : X) :=
  P.weight x • Double.simple ((P.left.sheet x).value K Δ) ((P.right.sheet x).value K Δ)

def value (K : Kernel 2) (Δ : ℝ) := ∫ x, P.atPoint K Δ x ∂μ

def sample (ξ : Probe) (x : X) :=
  P.weight x • tensor (P.left.read ξ x) (P.right.read ξ x)

def read (ξ : Probe) := ∫ x, P.sample ξ x ∂μ

end Packet

abbrev Output (K : Kernel 2) (Δ : ℝ) := Copies K Δ × (Probe → DoubleAngle)

def Image (K : Kernel 2) (Δ α : ℝ) : Submodule ℝ (Output K Δ) :=
  Submodule.span ℝ {v | ∃ (X : Type) (_ : TopologicalSpace X) (_ : SecondCountableTopology X)
    (_ : MeasurableSpace X) (_ : BorelSpace X) (μ : Measure X) (_ : IsFiniteMeasure μ)
    (P : Packet α μ), v = (P.value K Δ,P.read)}

theorem image_mem [SecondCountableTopology X] [BorelSpace X] [IsFiniteMeasure μ]
    (P : Packet α μ) (K : Kernel 2) (Δ : ℝ) :
    (P.value K Δ,P.read) ∈ Image K Δ α :=
  Submodule.subset_span ⟨X,_,inferInstance,_,inferInstance,μ,inferInstance,P,rfl⟩

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
