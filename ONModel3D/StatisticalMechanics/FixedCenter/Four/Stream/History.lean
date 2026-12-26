module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.Single

/-! Insert two families of phases into a complete radial record or a single-time profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream

open Finset MeasureTheory PhaseDiagram Moderate
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ}

open Large.Plane (place)

abbrev History (N : ℕ+) (V E : Type) (m : ℕ) :=
  ((V → Spin N) × (Center E → ℝ)) × (Branch E → Fin m → ℝ)

abbrev Frame (V E : Type) (m : ℕ) := Bool × Chain.Vertex V E m

def Supported (r : History N V E m) : Prop :=
  (∀ l, 0 < r.1.2 l) ∧ ∀ i j, 0 < r.2 i j

def frames (N : ℕ+) (V E : Type) [Fintype V] [Fintype E] (m : ℕ) : Measure (History N V E m) :=
  ((LeeYang.prior V N).prod (Measure.pi fun _ : Center E => Normal.radial)).prod
    (Measure.pi fun _ : Branch E => Polar.radii m)

namespace Graph
variable (G : Graph N V E)

def pose (σ : V → Spin N) (θ : Bool → V → Circle) : V → Spin N :=
  place G.axes.cd (place G.axes.ab σ (θ true)) (θ false)

def film (r : History N V E m) (θ : Frame V E m → Circle) : Path N V E m :=
  ((G.pose r.1.1 (fun p i => θ (p,.inl (.inl i))),
    fun l => (r.1.2 l : ℂ) * θ (l.2,.inl (.inr l.1))),
    fun i => Polar.points (r.2 i) (fun j => θ (i.2,.inr (i.1,j))))

def shot (p : Profile N V E) (θ : Table V E → Circle) : Scene N V E :=
  ((G.pose p.1.1 (fun l i => θ (l,.inl i)),
    fun l => (p.1.2 l : ℂ) * θ (l.2,.inr (.inl l.1))),
    fun i => (p.2 i : ℂ) * (θ (i.2,.inr (.inr i.1)) / θ (i.2,.inr (.inl i.1.1)) : Circle))

def factor (t : E → ℝ) (q : Base N V E) (Y : Branch E → ℂ) (i : Side E) : ℂ :=
  let A := G.A q.1 (corner G.u G.v i) true
  let C := q.2 (i.1,true)
  let D := C * Y (i,true)
  Complex.exp (Normal.dot (-Chain.shift t i) D A - Normal.dot 0 D A)

def boost [Fintype E] (t : E → ℝ) (z : Path N V E m) : ℂ :=
  ∏ i, G.factor t z.1 (fun j => Polar.last (z.2 j)) i

end Graph

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream
end
