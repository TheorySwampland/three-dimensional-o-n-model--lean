module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Damp
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Blend
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Tower

/-! The pendant law in the coordinates of the vector path
expansion, with or without independent Gaussian observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot

open Finset MeasureTheory Moderate
open Moderate.Coupling (Distinct)
open scoped InnerProductSpace

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}
  {β s h : ℝ} {p : Site →+ T} {a b c d : Fin N}

/-- Interaction matrix with both orientations of each bond. -/
def J (β : ℝ) (p : Site →+ T) (i j : Vertex T) : ℝ :=
  ∑ e : Bond T, ((if source e = i ∧ sink p e = j then strength β e else 0) +
    (if source e = j ∧ sink p e = i then strength β e else 0))

def u (a : Fin N) (h : ℝ) (i : Vertex T) : SpinSpace N :=
  load h i • EuclideanSpace.single a 1

def B (a b : Fin N) (s : ℝ) (i : Vertex T) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun k => if k = a ∨ k = b then 0 else load (2*s) i

def lift (w : T → ℝ) : Vertex T → ℝ := Sum.elim (fun _ => 0) w

def C (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) : ℝ :=
  Real.exp (s * Fintype.card T) / LeeYang.partition (pendantAction β p a b s h)

def g (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) (y : Vertex T → SpinSpace N) : ℝ :=
  C β p a b s h * Wick.weight (B a b s) y

def f (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) (c : Fin N)
    (S : Finset T) (ξ : S → ℝ) (y : Vertex T → SpinSpace N) : ℝ :=
  g β p a b s h y * Noise.phi S (fun k : T => y (.inr k) c) ξ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot
end
