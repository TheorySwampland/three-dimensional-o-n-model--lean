module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Recursion

/-! A single long interval of the bridge after removal of the field.
The starting radii can be arbitrary. The terminal set, auxiliary
measure and height functions are kept fixed at the entrance cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

open MeasureTheory NonGaussian Budget Height Height.Experiment Bridge
open scoped ENNReal Classical

structure Stage (I E Ω : Type) [MeasurableSpace Ω] where
  graph : Bridge.Graph I E
  initial : I → ℝ
  start : I
  ends : Finset I
  loc : I → Site
  law : Measure Ω
  height : Segment → Ω → Wave.Space → ℝ
  slope : Segment → Ω → Wave.Space → ℝ
  K : ℝ
  A : ℝ
  rate : ℝ
  old : List Segment
  s : Segment

namespace Stage

variable {I E Ω : Type} [MeasurableSpace Ω] (z : Stage I E Ω)

def screens := Height.test z.loc z.K z.A z.height z.slope

def hit (x : I) := parent z.loc z.K z.s x

def targets (x : I) := cell z.loc z.s z.ends x

def tiles := z.ends.image fun x => tile z.s.v (z.loc x)

def pick (u : ↥z.tiles) : I := (Finset.mem_image.mp u.property).choose

theorem pick_mem (u : ↥z.tiles) : z.pick u ∈ z.ends :=
  (Finset.mem_image.mp u.property).choose_spec.1

theorem pick_tile (u : ↥z.tiles) : tile z.s.v (z.loc (z.pick u)) = u.val :=
  (Finset.mem_image.mp u.property).choose_spec.2

abbrev Ticket (x : I) := Entry (z.hit x)

def prior (x : I) (e : z.Ticket x) :=
  Height.weight z.rate z.old z.screens x (e.word [])

def pass (x : I) (e : z.Ticket x) (b : I) (w : List I) :=
  ∫⁻ ω, (z.screens z.s b w).indicator (z.prior x e) ω ∂z.law

structure Valid : Prop where
  nonnegative : 0 ≤ z.initial
  large : 8 ≤ z.K
  ordered : ∀ t ∈ z.old, z.s.v ≤ t.u ∧ t.u ≤ t.v
  length : z.s.u ≤ z.s.v
  measured : ∀ t ∈ z.old, ∀ b w, MeasurableSet (z.screens t b w)

abbrev Reading := ∀ x : I, z.Ticket x → (I → ℝ) → ℝ≥0∞

abbrev Known (f : z.Reading) := ∀ x e, Measurable fun t : Bridge.History I => f x e (t 0)

def Fresh (x : I) (q : I → ℝ) : Prop :=
  0 ≤ q ∧ q ≤ z.initial ∧ ∀ i, z.hit x i → q i = z.initial i

variable [Fintype I] [Fintype E] [DecidableEq I]

def incoming :=
  Height.total z.law z.ends (ordinary z.graph z.initial z.start)
    (Height.weight z.rate z.old z.screens)

def outgoing :=
  Height.total z.law z.ends (ordinary z.graph z.initial z.start)
    (Height.weight z.rate (z.old ++ [z.s]) z.screens)

def atCell (f : z.Reading) (x : I) : ℝ≥0∞ :=
  ∑' e : z.Ticket x, arrival z.graph z.initial z.start e.val.2 e.val.1 (fun t => f x e (t 0))

def mix (f : z.Reading) := ∑ u : ↥z.tiles, z.atCell f (z.pick u)

def startRow : z.Reading := fun x e q =>
  (∫⁻ ω, z.prior x e ω ∂z.law) * row z.graph q e.val.2 (z.targets x) 1

def passRow : z.Reading := fun x e q =>
  row z.graph q e.val.2 (z.targets x) (z.pass x e)

end Stage
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
