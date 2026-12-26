module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.History
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Graph
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Law
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Polar

/-! The single-time record fixes the phases of original spins to zero. Angles of the leaves are measured from the axes of the original graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.View

open Finset MeasureTheory PhaseDiagram Moderate
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ}

open Large.Plane (place place_other)
open Four.Stream
open Four.Normal (parts)
variable (G : Graph N V E) {s : ℝ}


def clear (p : Profile N V E) : Profile N V E :=
  ((G.pose p.1.1 1,p.1.2),p.2)

def record (s : ℝ) (q : Snapshot N V E) := clear G (G.profile s q)

def raw (x : Scene N V E) : Table V E → Circle
  | (p,.inl i) => (parts (G.A x.1.1 i p)).2
  | (p,.inr (.inl e)) => (parts (x.1.2 (e,p))).2
  | (p,.inr (.inr i)) => (parts (x.1.2 (i.1,p))).2 * (parts (x.2 (i,p))).2

def phase (s : ℝ) (x : Snapshot N V E) := raw G (G.scatter s x)

def Regular (p : Profile N V E) := Positive p ∧ ∀ i l, 0 < ‖G.A p.1.1 i l‖

variable [Fintype V] [Fintype E]

def joint (s : ℝ) (p : Profile N V E) (θ : Table V E → Circle) :=
  G.rho s p * XY.angleWeight (Word.graph G) (Word.rates G s p) 1 θ

def angles (s : ℝ) (p : Profile N V E) :=
  Word.law (Word.graph G) (Word.rates G s p)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.View
end
