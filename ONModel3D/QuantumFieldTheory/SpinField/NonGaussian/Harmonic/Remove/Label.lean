module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Cut

/-! Possible charges at a center and its auxiliary site. A double consumes the price of four charge units in the row bound. Removing it can create two ordinary legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove

open MeasureTheory Dipole Bridge.Arm StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Row
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {x y : ι → Site} {V : ι → ι → ℝ} {i j : ι} {U B : ℝ}

inductive Label
  | empty | pos | neg | tipPos | tipNeg | dipPos | dipNeg | twoPos | twoNeg | twoPosTip | twoNegTip
  deriving DecidableEq

namespace Label

def flip : Label → Label
  | empty => empty
  | pos => neg
  | neg => pos
  | tipPos => tipNeg
  | tipNeg => tipPos
  | dipPos => dipNeg
  | dipNeg => dipPos
  | twoPos => twoNeg
  | twoNeg => twoPos
  | twoPosTip => twoNegTip
  | twoNegTip => twoPosTip

def degree : Label → ℕ
  | empty => 0
  | pos | neg | tipPos | tipNeg => 1
  | dipPos | dipNeg => 2
  | twoPos | twoNeg => 3
  | twoPosTip | twoNegTip => 4

def atom (p t : Site) : Label → XY.Charge Site
  | empty => 1
  | pos => evaluation p
  | neg => (evaluation p)⁻¹
  | tipPos => evaluation t
  | tipNeg => (evaluation t)⁻¹
  | dipPos => evaluation p / evaluation t
  | dipNeg => evaluation t / evaluation p
  | twoPos => evaluation p ^ 2
  | twoNeg => (evaluation p ^ 2)⁻¹
  | twoPosTip => evaluation p ^ 2 / evaluation t
  | twoNegTip => evaluation t / evaluation p ^ 2

def fee (U B : ℝ) : Label → ℝ
  | empty => 1
  | pos | neg | tipPos | tipNeg => 2*Real.sqrt U
  | dipPos | dipNeg => 4*U
  | twoPos | twoNeg => 4*B
  | twoPosTip | twoNegTip => 4*B*(2*Real.sqrt U)

theorem degree_flip (q : Label) : q.flip.degree = q.degree := by cases q <;> rfl

theorem fee_flip (q : Label) (U B : ℝ) : fee U B q.flip = fee U B q := by cases q <;> rfl

theorem atom_flip (q : Label) (p t : Site) : atom p t q.flip = (atom p t q)⁻¹ := by
  cases q <;> simp [atom,flip]

theorem fee_pos (q : Label) (hU : 0 < U) (hB : 0 < B) : 0 < fee U B q := by
  cases q <;> simp only [fee] <;> positivity

def Heavy (q : Label) := q = twoPos ∨ q = twoPosTip
def Light (q : Label) := q = pos ∨ q = tipPos ∨ q = dipPos ∨ q = dipNeg

end Label

def word (x y : ι → Site) (p : ι → Label) := ∏ i, Label.atom (x i) (y i) (p i)
def cost (U B : ℝ) (p : ι → Label) := ∏ i, Label.fee U B (p i)
def degree (p : ι → Label) := ∑ i, (p i).degree

omit [DecidableEq ι] in
theorem cost_pos (hU : 0 < U) (hB : 0 < B) (p : ι → Label) : 0 < cost U B p :=
  Finset.prod_pos fun _ _ => Label.fee_pos _ hU hB

def Bound (ν : ProbabilityMeasure (SpinConfiguration 2)) (x y : ι → Site) (U B : ℝ)
    (p : ι → Label) := corr ν (word x y p) ≤ cost U B p

omit [DecidableEq ι] in
theorem bound_flip (p : ι → Label) :
    Bound ν x y U B (Label.flip ∘ p) ↔ Bound ν x y U B p := by
  simp only [Bound,Function.comp_def,word,cost,Label.atom_flip,Label.fee_flip,
    Finset.prod_inv_distrib,corr_inv]

omit [DecidableEq ι] in
theorem degree_flip (p : ι → Label) : degree (Label.flip ∘ p) = degree p := by
  simp only [degree,Function.comp_def,Label.degree_flip]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove
end
