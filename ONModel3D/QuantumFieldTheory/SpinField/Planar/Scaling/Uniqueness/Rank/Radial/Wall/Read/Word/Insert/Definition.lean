module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Grid

/-! Normalize the inserted dipole by its actual lattice mean. Only an
upper bound for the remaining angular conditional mean is needed in
the one-sided insertion argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond.Single
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window
open Stress.Shear.Net.Window (Atom radial radial_eq interior_of_valid)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Thermal.Dose.Neutral.Fourier (Label cosine product leg)
open Thermal.Dose.Leg (Geometry)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {m k : ℕ} {g : Fin m → RealTest} {s : Spacing}

open Thermal.Infrared hiding sample
open Thermal.Bond (D D_pos)
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {n : ℕ}

local notation "rad" => Thermal.Bond.width

open NonGaussian.Dipole (corr)

def adjust (ν : Thermal.Bond.State) (P : Replica.Table) : Replica.Table :=
  { P with weight := fun k => P.weight k / corr ν (P.word k) }

def Priced (ν : Thermal.Bond.State) (B P : Replica.Table) (C : ℝ) : Prop :=
  ∀ r, P.weight r ≠ 0 → 0 < corr ν (P.word r) ∧
    (∑ j, B.weight j * Replica.pair ν (B.word j) (P.word r)) ≤ C * corr ν (P.word r)

def overlap (B P : Replica.Table) (v : Replica.Word → ℝ) :=
  ∑ j, B.weight j * ∑ k, P.weight k * Replica.Compute.pair v (B.word j) (P.word k)

def positivePart (ν : Thermal.Bond.State) (B A : Replica.Table) : Thermal.Bond.Observable :=
  ∑ k, ∑ i, ∑ j, (B.weight k * A.weight i * A.weight j) •
    ((1/2:ℝ) • (corr ν (A.word i / A.word j) •
      (Replica.cosine (B.word k) * Replica.cosine (A.word i * A.word j)) +
      corr ν (A.word i * A.word j) •
      (Replica.cosine (B.word k) * Replica.cosine (A.word i / A.word j))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
