module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Region.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Control

/-! The two moving legs have disjoint compact supports avoiding all
fixed legs. Only the two within-window diagonals are omitted from the
uniform geometric constants. -/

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

namespace Initial

variable {a : Sheet} {R : Region a} {M : ℝ}

def Region.all (R : Region a) := (R.left ∪ R.right) ∪ Set.range a.z

structure Bounds (Δ M : ℝ) (R : Region a) : Prop where
  one : 1 ≤ M
  lower : ∀ x ∈ R.all, 1 ≤ M * mass Δ x
  image : ∀ x ∈ R.all, ∀ y ∈ R.all, edge Δ (inversion x) y ≤ M
  separate : ∀ x ∈ R.left, ∀ y ∈ R.right, edge Δ x y ≤ M
  mixed : ∀ x ∈ R.left ∪ R.right, ∀ i, edge Δ x (a.z i) ≤ M
  fixed : ∀ i j, i ≠ j → edge Δ (a.z i) (a.z j) ≤ M

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
