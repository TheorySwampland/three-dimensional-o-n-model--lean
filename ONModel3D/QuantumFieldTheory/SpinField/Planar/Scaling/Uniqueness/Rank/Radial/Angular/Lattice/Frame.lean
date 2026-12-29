module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Trig.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Matching.Definition

/-! An angular probe assigns a lattice site and a nonnegative unit
to each punctured location. A weighted sheet pays for close pairs
within its own table. The same data will be used on both sides of
the spherical reflection. -/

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

def gap (α : ℝ) (x y : Point 2) := 1 + radius (x-y) ^ (-α)

theorem gap_one (α : ℝ) (x y : Point 2) : 1 ≤ gap α x y :=
  le_add_of_nonneg_right (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

structure Probe where
  site : Point 2 → Site
  measurable : Measurable site
  unit : Point 2 → ℝ
  nonneg : ∀ x, 0 ≤ unit x
  continuous : ∀ x ≠ 0, ContinuousAt unit x

def Probe.multiplier (ξ : Probe) (z : Config 2 n) := ∏ i, ξ.unit (z i)

def Probe.mode (ξ : Probe) (q : Fin n → Bool) (z : Config 2 n) : Angle :=
  ξ.multiplier z • test (charge q (ξ.site ∘ z))

def Probe.read (ξ : Probe) (a : Sheet) := ξ.mode a.q a.z

structure Sized (α M : ℝ) (z : Config 2 n) (d : Fin n → ℝ) : Prop where
  pos : ∀ i, 0 < d i
  le : ∀ i, d i ≤ 1
  pair : ∀ i j, i ≠ j → d i * d j * gap α (z i) (z j) ≤ M

structure Track (α : ℝ) (X : Type) [TopologicalSpace X] where
  n : ℕ
  q : Fin n → Bool
  z : X → Config 2 n
  continuous : Continuous z
  good : ∀ x, Good (z x)
  range : ∃ S : Set (Point 2), IsCompact S ∧
    (∀ u ∈ S, u ≠ 0 ∧ radius u < 1) ∧ ∀ x i, z x i ∈ S
  d : X → Fin n → ℝ
  paid : ∃ M : ℝ, 1 ≤ M ∧ ∀ x, Sized α M (z x) (d x)

namespace Track

variable {X : Type} [TopologicalSpace X] (a : Track α X)

def sheet (x : X) : Sheet := ⟨a.n,a.q,a.z x,a.good x⟩

def fee (x : X) := (∏ i, a.d x i)⁻¹

def read (ξ : Probe) (x : X) := ξ.read (a.sheet x)

end Track

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
