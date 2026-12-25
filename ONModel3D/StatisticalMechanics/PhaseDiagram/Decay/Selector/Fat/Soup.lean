module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Distance
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Closed
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Growth
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass.Count
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass.Upper
public import Mathlib.GroupTheory.Perm.Cycle.Factors

/-! The circles of a critical state in the limit of the lattice, read in cells: what the
assembly of decay-vanish.md, section five, takes from the state. The masses of the permutations
of the marks give the means of the double labels, a permutation with one cycle being one
circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory
open Mass (Space tours)
open scoped Classical ENNReal

/-- The reflection of the cells. -/
def mirror (x : Cell) : Cell := Function.update x 0 (-1 - x 0)

/-- The cells of a cube. -/
def cube (D g : ℕ) : Finset Cell := Fintype.piFinset fun _ => Ico (-(D * 2 ^ g : ℕ) : ℤ) (D * 2 ^ g : ℕ)

/-- The cells of a cube on the left with a distance from the plane. -/
def half (D b g : ℕ) : Finset Cell := (cube D g).filter fun x => x 0 + 2 ^ (g - b) < 0

/-- A trapezoid which is one in the middle of the unit interval. -/
def trapezoid (g : ℕ) (s : ℝ) : ℝ :=
  max 0 (min 1 (min (2 ^ (g + 3) * s - 1) (2 ^ (g + 3) * (1 - s) - 1)))

/-- The window of a cell. -/
def bump (g : ℕ) (x : Cell) (y : Space) : ℝ := ∏ k, trapezoid g (2 ^ g * y k - x k)

/-- The path through the windows of the cells to a potential. -/
def relay (g : ℕ) (F : Space → ℝ≥0∞) : List Cell → Space → ℝ≥0∞
  | [] => F
  | x :: l => fun y => ∫⁻ u, ENNReal.ofReal (bump g x u) *
      (ENNReal.ofReal (‖y - u‖⁻¹) * relay g F l u)

/-- The path between two potentials. -/
def passage (g : ℕ) (F F' : Space → ℝ≥0∞) : List Cell → ℝ≥0∞
  | [] => 0
  | x :: l => ∫⁻ u, ENNReal.ofReal (bump g x u) * (F u * relay g F' l u)

/-- The permutations with one cycle. -/
def cycles (V : Type) [Fintype V] : Finset (Equiv.Perm V) := Circle.wheels univ

/-- The number of the cycles. -/
def turns {V : Type} [Fintype V] (σ : Equiv.Perm V) : ℕ := σ.cycleFactorsFinset.card

/-- The permutations which move every mark and join only neutral sets. -/
def neutral {V : Type} [Fintype V] (c : V → ZMod 3) : Finset (Equiv.Perm V) :=
  univ.filter fun σ => (∀ v, σ v ≠ v) ∧ Quiet σ c

/-- The mass of all circles through the marks. -/
def circle {V : Type} [Fintype V] (m : (V → Cell) → Equiv.Perm V → ℝ) (z : V → Cell) : ℝ :=
  ∑ σ ∈ cycles V, m z σ

/-- The mean of the double labels with charges at the marks. -/
def mean {V : Type} [Fintype V] (m : (V → Cell) → Equiv.Perm V → ℝ) (z : V → Cell)
    (c : V → ZMod 3) : ℝ := ∑ σ ∈ neutral c, (3 / 2) ^ turns σ * m z σ

/-- A magnetic square: pairs of windows of ordinary labels, given by the potentials of their
mirror images, and its reflected norm. -/
structure Square where
  card : ℕ
  first : Fin card → Space → ℝ
  second : Fin card → Space → ℝ
  norm : ℝ

/-- Several marks in cells, with their charges. -/
structure Word where
  Mark : Type
  [fintype : Fintype Mark]
  place : Mark → Cell
  charge : Mark → ZMod 3

attribute [instance] Word.fintype

variable (α : ℝ) (m : ℕ → ∀ (V : Type) [Fintype V], (V → Cell) → Equiv.Perm V → ℝ)

/-- The mean of a word with a mirrored magnetic square: paths through some marks. -/
def meet (g : ℕ) (Q : Square) (w : Word) : ℝ :=
  ∑ S : Finset w.Mark, ∑ l ∈ tours S.card S, if ∑ v ∈ S, w.charge v = 1 then
    3 * α ^ S.card * (∑ k, passage g (fun u => ENNReal.ofReal (Q.first k u))
      (fun u => ENNReal.ofReal (Q.second k u)) (l.map w.place)).toReal *
      mean (m g {v // v ∉ l}) (fun v => w.place v) (fun v => w.charge v) else 0

/-- The mean of a word with the mirror image of another one. -/
def mirrored (g : ℕ) (w w' : Word) : ℝ :=
  mean (m g (w.Mark ⊕ w'.Mark)) (Sum.elim w.place fun v => mirror (w'.place v))
    (Sum.elim w.charge fun v => -w'.charge v)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
