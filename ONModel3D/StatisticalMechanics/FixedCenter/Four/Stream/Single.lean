module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.Profile

/-! Single-time readings and the densities of the central and endpoint variables in the complex plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream

open Finset MeasureTheory PhaseDiagram Moderate
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ}

abbrev Scene (N : ℕ+) (V E : Type) := Base N V E × (Branch E → ℂ)
abbrev Table (V E : Type) := Bool × Leaf.Vertex V E

namespace Graph
variable (G : Graph N V E)

def scatter (s : ℝ) (q : Snapshot N V E) : Scene N V E :=
  (q.1, G.Z q.1 s q.2)

def visible (x : Scene N V E) : Profile N V E :=
  ((x.1.1,fun e => ‖x.1.2 e‖),fun i => ‖x.2 i‖)

variable [Fintype V] [Fintype E]

def snap (s : ℝ) : Measure (Snapshot N V E) :=
  G.pool.prod (Mesh.step (Index E) s)

def sceneDensity (s : ℝ) (x : Scene N V E) :=
  G.density x.1 * ∏ i, Normal.pdf s (1 + (s:ℂ) * G.drift x.1 i) (x.2 i)

def pathDensity (Δ : ℝ) (z : Path N V E m) :=
  G.density z.1 * ∏ i, Polar.density Δ (G.drift z.1 i) (z.2 i)

def gain (t : E → ℝ) (s : ℝ) (x : Snapshot N V E) :=
  Leaf.gain G.u G.v (G.amp x.1 true) t s (G.T x.1 s x.2 true)

instance snap_probability (s : ℝ) : IsProbabilityMeasure (G.snap s) := by
  unfold snap
  infer_instance

end Graph

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream
end
