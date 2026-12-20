module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Strength
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Feature
public import Mathlib.Probability.UniformOn

/-! The sign and circle directions used in embedding/association/longitudinal.md,
lines 33–38 and continuity/small.md, lines 68–92. The third reading is the
second cosine in the expansion of two consecutive bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Radial

open Critical.AxialComparison
open scoped unitInterval

variable {V E Ω : Type}

def pair (p q : ℝ × ℝ) := p.1*q.1 + p.2*q.2

def face (d : Ω → ℝ × ℝ) (i : V) (z : V → Ω) := (d (z i)).1

def edge (d : Ω → ℝ × ℝ) (i j : V) (z : V → Ω) := pair (d (z i)) (d (z j))

def triple (d : Ω → ℝ × ℝ) (i j k : V) (z : V → Ω) :=
  2 * edge d i j z * edge d j k z - edge d i k z

inductive Word (d : Ω → ℝ × ℝ) : ((V → Ω) → ℝ) → Prop where
  | face (i : V) : Word d (Radial.face d i)
  | edge (i j : V) : Word d (Radial.edge d i j)
  | triple (i j k : V) : Word d (Radial.triple d i j k)

theorem Word.continuous [TopologicalSpace Ω] {d : Ω → ℝ × ℝ} {F : (V → Ω) → ℝ}
    (h : Word d F) (hd : Continuous d) : Continuous F := by
  cases h with
  | face => unfold Radial.face; fun_prop
  | edge => unfold Radial.edge pair; fun_prop
  | triple => unfold Radial.triple Radial.edge pair; fun_prop

variable [Fintype V] [Fintype E]

def factor (d : Ω → ℝ × ℝ) (x y : E → V) (J : E → ℝ) (h : V → ℝ)
    (u : V → I) (z : V → Ω) : ℝ :=
  Real.exp ((∑ e, bondStrength x y J u e * edge d (x e) (y e) z) +
    ∑ i, (h i * radius u i) * face d i z)

variable [MeasurableSpace Ω]

def normalizer (μ : Measure Ω) (d : Ω → ℝ × ℝ) (x y : E → V) (J : E → ℝ) (h : V → ℝ)
    (u : V → I) : ℝ :=
  ∫ z, factor d x y J h u z ∂Measure.pi fun _ => μ

def average (μ : Measure Ω) (d : Ω → ℝ × ℝ) (x y : E → V) (J : E → ℝ) (h : V → ℝ)
    (F : (V → Ω) → ℝ) (u : V → I) : ℝ :=
  (∫ z, F z * factor d x y J h u z ∂Measure.pi fun _ => μ) / normalizer μ d x y J h u

structure Direction (μ : Measure Ω) (d : Ω → ℝ × ℝ) (x y : E → V) (J : E → ℝ) (h : V → ℝ) :
    Prop where
  partition : BlockPartition (normalizer μ d x y J h)
  continuous : ∀ {F}, Word d F → Continuous (average μ d x y J h F)
  mono : ∀ {F}, Word d F → Monotone (average μ d x y J h F)
  mem : ∀ {F}, Word d F → ∀ u, average μ d x y J h F u ∈ Set.Icc (0:ℝ) 1
  assoc : ∀ {F}, Word d F → ∀ i u,
    average μ d x y J h F u * average μ d x y J h (face d i) u ≤
      average μ d x y J h (F * face d i) u

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
