module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Definition

/-! The displaced update sum and the zeroth and first moments of the
same array of lattice observables. The sign convention moves the support
of the reading by the marked cell minus the old root cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

/-- Displaced sum over the marked cells. -/
def shiftSum (r : ℕ) (W : Site → Observable) : Observable :=
  ∑ u ∈ box r, fun σ => W u (moveSpin u σ)

/-- The zeroth order term in the mirror expansion. -/
def total (r : ℕ) (W : Site → Observable) : Observable :=
  ∑ u ∈ box r, W u

/-- The three first order terms before applying the translation generators. -/
def first (r : ℕ) (W : Site → Observable) (j : Fin 3) : Observable :=
  ∑ u ∈ box r, (u j : ℝ) • W u

/-- Pointwise plan average, with the cell multiplicity still included. -/
def mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → Observable) : Observable :=
  fun σ => ∫ ω, F ω σ ∂μ

/-- A plan assigns finitely many old roots and marked changes to each
lattice cell. Labels may be relabelled when the origin is moved. -/
structure Stage (Ω I K : Type*) where
  roots : Ω → Site → Finset I
  marks : Ω → Site → Finset K
  change : Ω → I → K → Observable

namespace Stage

variable {Ω I K : Type*} (A : Stage Ω I K)

/-- Old root in the origin cell and a change in cell u. -/
def outgoing (ω : Ω) (u : Site) : Observable :=
  ∑ i ∈ A.roots ω 0, ∑ k ∈ A.marks ω u, A.change ω i k

/-- Change in the origin cell and the old root in cell -u. -/
def incoming (ω : Ω) (u : Site) : Observable :=
  ∑ k ∈ A.marks ω 0, ∑ i ∈ A.roots ω (-u), A.change ω i k

variable [MeasurableSpace Ω]

def values (μ : Measure Ω) (u : Site) : Observable :=
  mean μ (fun ω => A.incoming ω u)

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
