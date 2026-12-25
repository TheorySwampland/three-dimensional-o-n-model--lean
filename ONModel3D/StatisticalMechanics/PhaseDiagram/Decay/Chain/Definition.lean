module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Riemann
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Complex

/-! Finite words of separated ordinary and double labels of one internal plane at a
large radius, for tensor/apply.md and tensor/close.md. An ordinary label is given by a
window or by a site and is divided by the square root of `axial R`, a double label sits at
a site and is divided by `double R`. A piece is a label in units of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ComplexConjugate

variable {N : ℕ+}

/-- A label on the lattice. The sign `true` is the positive one. -/
inductive Atom where
  /-- A double label at a site. -/
  | pole (s : Bool) (x : Site)
  /-- A window of ordinary labels. -/
  | wave (s : Bool) (w : Site →₀ ℝ)

/-- The sites read by a label. -/
def Atom.region : Atom → Finset Site
  | .pole _ x => {x}
  | .wave _ w => w.support

/-- The number itself or its conjugate. -/
def signed (s : Bool) (z : ℂ) : ℂ := if s then z else conj z

/-- The value of a label in the units of the radius `R`. -/
def Atom.value (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) :
    Atom → SpinConfiguration N → ℂ
  | .pole s x, σ => signed s (coord i j (σ x) ^ 2) / (double i j ν R : ℂ)
  | .wave s w, σ => signed s (w.sum fun x a => (a : ℂ) * coord i j (σ x)) /
      (Real.sqrt (axial i j ν R) : ℂ)

/-- The value of a word. -/
def value (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (W : List Atom)
    (σ : SpinConfiguration N) : ℂ := (W.map fun a => a.value i j ν R σ).prod

/-- The mean of a word. -/
def mean (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (W : List Atom) : ℝ :=
  (∫ σ, value i j ν R W σ ∂ν.toMeasure).re

/-- A label in units of the radius. -/
inductive Piece where
  /-- A double label at a point. -/
  | pole (s : Bool) (p : Space)
  /-- One ordinary label at a point. -/
  | spot (s : Bool) (p : Space)
  /-- A window, sampled in the box of radius `L * R`. -/
  | wave (s : Bool) (L : ℕ) (f : Space → ℝ)

/-- The window with density `f` at the radius `R`. -/
def sample (R L : ℕ) (f : Space → ℝ) : Site →₀ ℝ :=
  ∑ x ∈ box (L * R), Finsupp.single x (f (point R x) / (R:ℝ)^3)

/-- The label on the lattice at the radius `R`. -/
def Piece.atom (R : ℕ) : Piece → Atom
  | .pole s p => .pole s (corner R p)
  | .spot s p => .wave s (Finsupp.single (corner R p) 1)
  | .wave s L f => .wave s (sample R L f)

/-- The closed set of points read by a piece. -/
def Piece.region : Piece → Set Space
  | .pole _ p => {p}
  | .spot _ p => {p}
  | .wave _ _ f => tsupport f

/-- A window is continuous with compact support in its box. -/
def Piece.Regular : Piece → Prop
  | .pole _ _ => True
  | .spot _ _ => True
  | .wave _ L f => Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ Metric.ball 0 L

/-- The mean of a word of pieces at the radius `R`. -/
def read (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W : List Piece) (R : ℕ) : ℝ :=
  mean i j ν R (W.map (Piece.atom R))

/-- Regular pieces with pairwise disjoint regions. -/
def Clear (W : List Piece) : Prop :=
  (∀ a ∈ W, a.Regular) ∧ W.Pairwise fun a b => Disjoint a.region b.region

/-- Two different points whose shadows on every coordinate axis coincide or are far apart. -/
def Apart (r : ℝ) (p q : Space) : Prop :=
  p ≠ q ∧ ∀ a : Fin 3, p a = q a ∨ 4 * r < |p a - q a|

/-- The pieces lie in balls around points which are apart. -/
structure IsCluster {n : ℕ} (c : Fin n → Space) (r : ℝ) (W : List Piece) : Prop where
  apart : ∀ k l, k ≠ l → Apart r (c k) (c l)
  inside : ∀ a ∈ W, ∃ k, a.region ⊆ Metric.closedBall (c k) r

/-- A radial cutoff of class `C ^ 2`, one on the ball of radius `ε` and zero outside the ball of
radius `2 * ε`. -/
def cap (ε : ℝ) (x : Space) : ℝ := Real.smoothTransition (2 - ‖x‖ ^ 2 / ε ^ 2)

/-- The window which reads the coefficient of the inverse distance to the origin and
annihilates harmonic functions. -/
def well (ε : ℝ) (x : Space) : ℝ := -(4 * Real.pi)⁻¹ * laplacian (cap ε) x

/-- The ordinary label contracted with whatever sits at `p`. -/
def Piece.well (s : Bool) (L : ℕ) (ε : ℝ) (p : Space) : Piece :=
  .wave s L fun x => Chain.well ε (x - p)

/-- The coefficient of the three-point function with both ordinary labels taken at the
double label, at the radii `1 / 16` and `1 / 4`. -/
def coefficient (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) : ℝ :=
  read i j ν [.well true 1 (1/16) 0,.well true 1 (1/4) 0,.pole false 0] R / 2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
