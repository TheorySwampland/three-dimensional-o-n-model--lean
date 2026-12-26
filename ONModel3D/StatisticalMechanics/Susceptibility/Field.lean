module

public import ONModel3D.StatisticalMechanics.Susceptibility.Definition
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Pair

/-! Two rotation planes with an optional orthogonal background, as in disorder/slice and disorder/gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility

open MeasureTheory LeeYang PhaseDiagram
open ExternalField.Decay (graphAction)
open Stiffness.Slab (profile)

/-- A finite graph with a rotation plane (i,j) and a second transverse axis k.
The optional original field uses a fourth coordinate and leaves at least
one further coordinate free. -/
structure Frame (N : ℕ+) (V E : Type) [Fintype E] [DecidableEq V] (D : ℝ) where
  u : E → V
  v : E → V
  J : E → ℝ
  i : Fin N
  j : Fin N
  k : Fin N
  w : V → Fin N → ℝ
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  off : ∀ e, u e ≠ v e
  simple : ∀ e e', u e = u e' → v e = v e' → e = e'
  directed : ∀ e e', u e = v e' → v e ≠ u e'
  ferro : ∀ e, 0 ≤ J e
  strength : ∀ e, J e ≤ D
  degree : ∀ x, (Finset.univ.filter (fun e => u e = x ∨ v e = x)).card ≤ 6
  nonneg : 0 ≤ D
  free_i : ∀ x, w x i = 0
  free_j : ∀ x, w x j = 0
  free_k : ∀ x, w x k = 0
  background : w = 0 ∨ ∃ (l : Fin N) (a : ℝ), l ≠ i ∧ l ≠ j ∧ l ≠ k ∧
    5 ≤ N.val ∧ 0 ≤ a ∧ a ≤ 1 ∧ w = profile l (fun _ => a)

namespace Frame

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D)

def action (f : V → ℝ) := graphAction A.u A.v A.J (A.w + profile A.i f) 0

def m (f : V → ℝ) (x : V) := mean (A.action f) fun σ => (σ x).val A.i

def T (f : V → ℝ) (x y : V) :=
  mean (A.action f) fun σ => (σ x).val A.j * (σ y).val A.j

def K (x y : V) := A.T 0 x y

def defect (f : V → ℝ) (x y : V) :=
  A.T f x y - (mean (A.action f) (fun σ => (σ x).val A.i * (σ y).val A.i) -
    A.m f x * A.m f y)

def source (f : V → ℝ) (x : V) := ∑ y, f y * A.K x y

def total (f : V → ℝ) := ∑ x, f x * A.m f x

def delta (f : V → ℝ) := ∑ x, ∑ y, f x * f y * A.defect f x y

end Frame

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility
end
