module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.Pool

/-! The radial density at a single time before averaging the angular graph. Each planar radius uses the measure 2πr dr. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream

open Finset MeasureTheory PhaseDiagram Moderate
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ}

/-- At a single time only the norms of the central variables and of the
relative endpoints enter the radial factors. -/
abbrev Profile (N : ℕ+) (V E : Type) := ((V → Spin N) × (Center E → ℝ)) × (Branch E → ℝ)

abbrev Angles (V E : Type) := Bool → Leaf.Vertex V E → Circle

def Positive (p : Profile N V E) : Prop :=
  (∀ e, 0 < p.1.2 e) ∧ ∀ i, 0 < p.2 i

def radial (N : ℕ+) (V E : Type) [Fintype V] [Fintype E] : Measure (Profile N V E) :=
  ((LeeYang.prior V N).prod (Measure.pi fun _ : Center E => Normal.radial)).prod
    (Measure.pi fun _ : Branch E => Normal.radial)

namespace Graph

variable (G : Graph N V E)

def profile (s : ℝ) (x : Snapshot N V E) : Profile N V E :=
  ((x.1.1,fun e => ‖x.1.2 e‖),fun i => ‖G.Z x.1 s x.2 i‖)

def α (p : Profile N V E) (l : Bool) (i : Side E) :=
  ‖G.A p.1.1 (corner G.u G.v i) l‖ * p.1.2 (i.1,l)

def branchRate (s : ℝ) (p : Profile N V E) (l : Bool) :=
  Leaf.strength (G.α p l) s (fun i => p.2 (i,l))

open scoped InnerProductSpace

def exterior (σ : V → Spin N) (e : E) : ℝ :=
  G.β * ⟪(σ (G.u e)).val, (σ (G.v e)).val⟫_ℝ -
    ∑ l, G.β * ‖G.A σ (G.u e) l + G.A σ (G.v e) l‖ ^ 2 / 2

def radialCost (s : ℝ) (p : Profile N V E) (e : E) :=
  G.exterior p.1.1 e - ∑ l, (p.1.2 (e,l) ^ 2 / (2*G.β) +
    (∑ o, (p.2 ((e,o),l) ^ 2 + 1) / (2*s)) + ∑ o, s * G.α p l (e,o) ^ 2 / 2)

variable [Fintype V] [Fintype E]

def prefactor (s : ℝ) :=
  ((2 * Real.pi * G.β)⁻¹) ^ Fintype.card (Center E) *
    ((2 * Real.pi * s)⁻¹) ^ Fintype.card (Branch E) / LeeYang.partition G.H

def rho (s : ℝ) (p : Profile N V E) :=
  G.prefactor s * Real.exp (∑ e, G.radialCost s p e)

end Graph

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream
end
