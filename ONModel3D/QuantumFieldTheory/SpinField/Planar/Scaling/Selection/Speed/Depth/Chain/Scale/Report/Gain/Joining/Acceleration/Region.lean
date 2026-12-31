module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Depth

/-! Compare two spatial systems, possibly with different spaces
of activities. Membership in an additive subgroup records
agreement of local jets. Its first index counts spare spatial
steps, the second is the layer. A change of layer can consume
one spatial step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

variable {E U F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Type*}

structure Process (P E U : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] where
  curve : P → Data E U
  start : P → U → E
  advance : P → ℕ → E → E
  mask : ℕ → Bool

namespace Process

variable (p : Process P E U)

def update (X : P → State E U) (t : P) : State E U :=
  (p.curve t).sweep (p.start t) (p.advance t) p.mask (X t)

def stage (n : ℕ) (t : P) : State E U :=
  (p.curve t).iter (p.start t) (p.advance t) p.mask n

def activity (X : P → State E U) (j : ℕ) (t : P) : E :=
  (p.curve t).field (X t) j

def feed (X : P → State E U) (j : ℕ) (t : P) : E :=
  (p.curve t).feed (p.start t) (p.advance t) (X t) j

def adjust (X : P → State E U) (j : ℕ) (t : P) : U :=
  (p.curve t).adjust (p.start t) (p.advance t) (X t) j

end Process

structure Region (P E U F V : Type*) [NormedAddCommGroup E] [NormedAddCommGroup U]
    [NormedAddCommGroup F] [NormedAddCommGroup V] where
  low : ℕ → ℕ → AddSubgroup ((P → U) × (P → V))
  high : ℕ → ℕ → AddSubgroup ((P → E) × (P → F))
  low_mono : ∀ {a b : ℕ}, a ≤ b → ∀ j, low b j ≤ low a j
  high_mono : ∀ {a b : ℕ}, a ≤ b → ∀ j, high b j ≤ high a j

structure Nearby (l : Region P E U F V) (a j : ℕ)
    (X : P → State E U) (Y : P → State F V) : Prop where
  start : ((fun t => (X t).v),fun t => (Y t).v) ∈ l.low a 0
  low : ∀ i ≤ j, ((fun t => (X t).low i),fun t => (Y t).low i) ∈ l.low a i
  high : ∀ i ≤ j, ((fun t => (X t).high i),fun t => (Y t).high i) ∈ l.high a i

structure Locality (l : Region P E U F V) (H J : ℕ)
    (x : Process P E U) (y : Process P F V) : Prop where
  mask : ∀ j < J, x.mask j = y.mask j
  read : ∀ a ≤ H, ∀ j ≤ J, ∀ {f g}, (f,g) ∈ l.high a j →
    ((fun t => (x.curve t).Q j (f t)),fun t => (y.curve t).Q j (g t)) ∈ l.low a j
  insert : ∀ a ≤ H, ∀ j ≤ J, ∀ {f g}, (f,g) ∈ l.low a j →
    ((fun t => (x.curve t).S j (f t)),fun t => (y.curve t).S j (g t)) ∈ l.high a j
  menu : ∀ a ≤ H, ∀ {f g}, (f,g) ∈ l.low a 0 →
    ((fun t => (x.curve t).J (f t)),fun t => (y.curve t).J (g t)) ∈ l.high a 0
  back : ∀ a < H, ∀ j < J, ∀ {f g}, (f,g) ∈ l.low (a+1) (j+1) →
    ((fun t => (x.curve t).R j (f t)),fun t => (y.curve t).R j (g t)) ∈ l.low a j
  linear : ∀ a < H, ∀ j < J, ∀ {f g}, (f,g) ∈ l.high (a+1) j →
    ((fun t => (x.curve t).A j (f t)),fun t => (y.curve t).A j (g t)) ∈ l.high a (j+1)
  initial : ∀ a < H, ∀ {f g}, (f,g) ∈ l.low (a+1) 0 →
    ((fun t => x.start t (f t)),fun t => y.start t (g t)) ∈ l.high a 0
  layer : ∀ a < H, ∀ j < J, ∀ {f g}, (f,g) ∈ l.high (a+1) j →
    ((fun t => x.advance t j (f t)),fun t => y.advance t j (g t)) ∈ l.high a (j+1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
