module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Basic
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Blend
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Tower

/-! Two planes and their Gaussian records on a finite mesh. The Brownian coordinates are local to their central spins, as in centerstep/stream.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream

open Finset MeasureTheory PhaseDiagram Moderate
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ}

/-- A pair of planes on a finite graph with uniform coupling. -/
structure Graph (N : ℕ+) (V E : Type) where
  u : E → V
  v : E → V
  β : ℝ
  pos : 0 < β
  a : Fin N
  b : Fin N
  c : Fin N
  d : Fin N
  axes : Coupling.Distinct a b c d

/-- In a layer label the first plane is `true`. In a coordinate label
the real part has index zero. A side labeled `true` starts at `u`. -/
abbrev Center (E : Type) := E × Bool
abbrev Branch (E : Type) := Side E × Bool
abbrev Index (E : Type) := Branch E × Fin 2
abbrev Base (N : ℕ+) (V E : Type) := (V → Spin N) × (Center E → ℂ)
abbrev Snapshot (N : ℕ+) (V E : Type) := Base N V E × Mesh.State (Index E)
abbrev World (N : ℕ+) (V E : Type) (m : ℕ) := Base N V E × Mesh.Sample m (Index E)
abbrev Path (N : ℕ+) (V E : Type) (m : ℕ) := Base N V E × (Branch E → Fin m → ℂ)

def point (x : Mesh.State (Index E)) (i : Branch E) : ℂ :=
  ⟨x (i,0), x (i,1)⟩

def now (ω : World N V E m) (j : ℕ) : Snapshot N V E :=
  (ω.1, Mesh.X ω.2 j)

namespace Graph

variable (G : Graph N V E)

def A (σ : V → Spin N) (i : V) (p : Bool) :=
  if p then coord G.a G.b (σ i) else coord G.c G.d (σ i)

def μ (σ : V → Spin N) (l : Center E) : ℂ :=
  (G.β : ℂ) * (G.A σ (G.u l.1) l.2 + G.A σ (G.v l.1) l.2)

def drift (q : Base N V E) (i : Branch E) : ℂ :=
  G.A q.1 (corner G.u G.v i.1) i.2 * conj (q.2 (i.1.1,i.2))

def Z (q : Base N V E) (s : ℝ) (x : Mesh.State (Index E)) (i : Branch E) : ℂ :=
  1 + (s : ℂ) * G.drift q i + point x i

def amp (q : Base N V E) (p : Bool) (i : Side E) : ℝ := ‖G.drift q (i,p)‖

def T (q : Base N V E) (s : ℝ) (x : Mesh.State (Index E)) (p : Bool) (i : Side E) :=
  ‖G.Z q s x (i,p)‖

def path (Δ : ℝ) (ω : World N V E m) : Path N V E m :=
  (ω.1, fun i j => G.Z ω.1 (Polar.time Δ j) (Mesh.X ω.2 (j.val+1)) i)

def k (z : Path N V E m) (p : Bool) (i : Side E) :=
  G.amp z.1 p i * Polar.last (fun j => ‖z.2 (i,p) j‖)

def start (q : Base N V E) : Base N V E := (q.1, G.μ q.1 + q.2)

variable [Fintype V] [Fintype E]

def H := exchange G.u G.v (fun _ => G.β) (N := N)

def pool : Measure (Base N V E) :=
  ((Record.law G.H).prod (Measure.pi fun _ : Center E => Normal.gauss G.β 0)).map G.start

def law (m : ℕ) (Δ : ℝ) : Measure (World N V E m) :=
  G.pool.prod (Mesh.law m (Index E) Δ)

end Graph

def innerRate (Δ : ℝ) (z : Path N V E m) (p : Bool) (i : Side E × Fin m) :=
  Polar.rate Δ (fun j => ‖z.2 (i.1,p) j‖) i.2

def Graph.ratio [Fintype V] [Fintype E] (G : Graph N V E) (Δ : ℝ) (t : E → ℝ)
    (z : Path N V E m) :=
  Chain.ratio G.u G.v (G.k z true) (innerRate Δ z true) t

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream
end
