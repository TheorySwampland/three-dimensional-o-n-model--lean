module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Push.Sign

/-! The signed single-site radius modification. Conjugation by the simultaneous rotation expresses the move in the original axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Push

open Finset MeasureTheory Real
open Four.Stream (Graph)
open Moderate.Coupling (Distinct)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open PhaseDiagram
open LeeYang (prior)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {a b c d : Fin N} {δ C : ℝ}

def plane (a b : Fin N) (θ : ℝ) (q : Spin N) :=
  LayerBridge.Capacity.turn a b (fun _ => 1) θ (fun _ : Unit => q) ()

def rotate (_hd : Distinct a b c d) (θ : ℝ) (q : Spin N) :=
  plane a c θ (plane b d θ q)

theorem rotate_swing {V E : Type} (G : Graph N V E) (θ : ℝ) (σ : V → Spin N) (i : V) :
    rotate G.axes θ (σ i) = Rotation.swing G θ σ i := rfl

theorem contract_mem (hδ : 0 < δ) (hδ' : δ ≤ 1/2) : 1-δ ∈ Set.Ico (1/2:ℝ) 1 := by
  constructor <;> linarith

def bump (hd : Distinct a b c d) (δ : ℝ) (neg : Bool) : Spin N → Spin N :=
  if h : 0 < δ ∧ δ ≤ 1/2 then
    plane a b (if neg then π else 0) ∘ Raise.stage hd.ab (contract_mem h.1 h.2)
  else id

def undo (hd : Distinct a b c d) (θ δ : ℝ) (neg : Bool) (q : Spin N) :=
  rotate hd (-θ) (bump hd δ neg (rotate hd θ q))

theorem bump_eq (hd : Distinct a b c d) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (neg : Bool) (q : Spin N) :
    bump hd δ neg q =
      plane a b (if neg then π else 0) (Raise.stage hd.ab (contract_mem hδ hδ') q) := by
  rw [bump, dite_eq_left ⟨hδ,hδ'⟩, Function.comp_apply]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Push
end
