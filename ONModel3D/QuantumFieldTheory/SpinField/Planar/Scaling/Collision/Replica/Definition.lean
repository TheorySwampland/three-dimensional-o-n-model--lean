module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Graph
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Double

/-! Two copies of a finite XY spin system. The signed vertical action
is written using both orientations of each vertical edge. Every mean
here is divided only by the original zero-field partition functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open MeasureTheory NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate

abbrev Sample (I : Type) := (I → Circle) × (I → Circle)

variable {I E : Type}

def spin (s : Sample I) : Bool × I → ℂ
  | (true,i) => s.1 i
  | (false,i) => s.2 i

/-- Twice the real pointwise overlap. -/
def overlap (s : Sample I) (i : I) : ℝ := 2 * XY.re (s.1 i / s.2 i)

def folded (s : Sample I) : Bool × I → ℂ
  | (true,i) => (s.1 i : ℂ) + s.2 i
  | (false,i) => Complex.I * ((s.1 i : ℂ) - s.2 i)

def word {J : Type} (f : J → ℂ) (p n : List J) : ℝ :=
  ((p.map f).prod * conj (n.map f).prod).re

def tilt [Fintype I] (v : I → ℝ) (s : Sample I) : ℝ :=
  Real.exp (∑ i, v i * overlap s i)

variable [Fintype I] [Fintype E] (g : Graph I E)

def mean (F : Sample I → ℝ) : ℝ :=
  (∫ s, F s * (XY.angleWeight g.charge g.coupling 1 s.1 *
      XY.angleWeight g.charge g.coupling 1 s.2) ∂(XY.product I).prod (XY.product I)) /
    vacuum g 1 ^ 2

def physical (v : I → ℝ) (p n : List (Bool × I)) : ℝ :=
  mean g fun s => word (spin s) p n * tilt v s

def observed (v : I → ℝ) (p n : List (Bool × I)) : ℝ :=
  mean g fun s => word (folded s) p n * tilt v s

def mass (v : I → ℝ) := physical g v [] []

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
end
