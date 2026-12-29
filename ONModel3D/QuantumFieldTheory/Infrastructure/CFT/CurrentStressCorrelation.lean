module

public import ONModel3D.QuantumFieldTheory.Infrastructure.CFT.CurrentCorrelation
public import ONModel3D.QuantumFieldTheory.Infrastructure.CFT.StressTensorCorrelation
public import ONModel3D.QuantumFieldTheory.Infrastructure.CFT.ConformalWard

/-! One family of separated scalar, current and stress correlators.
The spin-one and spin-two divergence equations apply with both species
of spectators. A single stress flux acts on all three kinds of fields. -/

@[expose] public section
noncomputable section
namespace QFTInfra.CFT

open QFTInfra.Foundation QFTInfra.Field.CorrelationFunction

/-- Scalars with labels I, polarized currents with labels A, and a polarized stress tensor. -/
abbrev CurrentStressLabel (d : ℕ) (I A : Type*) : Type _ := CurrentLabel d I A ⊕ Frame d

/-- All orders and all orderings of the three species. -/
abbrev CurrentStressKernel (d : ℕ) (I A : Type*) : Type _ :=
  SeparatedKernel d (CurrentStressLabel d I A) ℝ

namespace CurrentStressKernel

variable {d : ℕ} {I A : Type*}

/-- Restriction which drops every stress insertion. -/
def currents (G : CurrentStressKernel d I A) : ScalarCurrentKernel d I A :=
  fun n l => G n (.inl ∘ l)

/-- Restriction to the indicated scalar basis and the stress tensor. -/
def stress {B : Type*} (G : CurrentStressKernel d I A) (basis : B → I) :
    ScalarStressKernel d B :=
  fun n l => G n (Sum.map (fun b => (.inl (basis b) : CurrentLabel d I A)) id ∘ l)

/-- Expose the current as the last summand for testing the divergence
with stress insertions present. This is a relabeling of G. -/
def currentSlots (G : CurrentStressKernel d I A) :
    ScalarCurrentKernel d (I ⊕ Frame d) A :=
  fun n l => G n (fun i => match l i with
    | .inl (.inl s) => .inl (.inl s)
    | .inl (.inr T) => .inr T
    | .inr j => .inl (.inr j))

/-- Dimensions Δ, d and d + 1, respectively. -/
def dimension (Δ : I → ℝ) : CurrentStressLabel d I A → ℝ :=
  ScalarStressKernel.dimension (ScalarCurrentKernel.dimension Δ)

/-- Orthogonal transformation of the vector and both tensor indices. -/
def transform (Q : Frame d) : CurrentStressLabel d I A → CurrentStressLabel d I A :=
  Sum.map (ScalarCurrentKernel.transform Q) (fun B => Q * B * Q.transpose)

/-- Spin part of the primary variation. An infinitesimal rotation
leaves a spacetime scalar unchanged. -/
def rotate [Zero I] (R : Frame d) : CurrentStressLabel d I A → CurrentStressLabel d I A
  | .inl (.inl _) => .inl (.inl 0)
  | .inl (.inr (a, v)) => .inl (.inr (a, R.mulVec v))
  | .inr B => .inr (R * B + B * R.transpose)

/-- A Cartesian component of the stress tensor. -/
def tensor (i j : Axis d) : CurrentStressLabel d I A := .inr (Matrix.single i j 1)

/-- Primary covariance, reflection positivity, both conservation
laws and conformal Ward flux on the same mixed functions. -/
structure IsConformal [Zero I] (G : CurrentStressKernel d I A) (Δ : I → ℝ) : Prop where
  primary : IsPrimaryCorrelation G (dimension Δ) transform
  current : ScalarCurrentKernel.IsConserved (currentSlots G)
  tensor : ScalarStressKernel.IsConservedTraceless G
  ward : HasConformalWardIdentity G CurrentStressKernel.tensor (dimension Δ) rotate

end CurrentStressKernel
end QFTInfra.CFT
end
