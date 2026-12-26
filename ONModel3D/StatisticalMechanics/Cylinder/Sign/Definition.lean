module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.HiddenSign
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Field
import Mathlib.Tactic

/-! A single hidden sign with positive external field, represented by adjoining one fixed ghost amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

def ghost (A : I → I → ℝ) (c : I → ℝ) : Option I → Option I → ℝ
  | none, none => 0
  | none, some i => c i
  | some i, none => c i
  | some i, some j => A i j

def extend (x : I → ℝ) : Option I → ℝ
  | none => 1
  | some i => x i

variable [Fintype I] [DecidableEq I]

def mass (A : I → I → ℝ) (c x : I → ℝ) := FixedCenter.Large.Wick.partition (ghost A c) (extend x)

def first (A : I → I → ℝ) (c : I → ℝ) (i : I) (x : I → ℝ) := FixedCenter.Large.Wick.pair (ghost A c) (some i) none (extend x)

def entry (A : I → I → ℝ) (c : I → ℝ) (i j : I) (x : I → ℝ) := 3 * FixedCenter.Large.Wick.four (ghost A c) (some i) none (some j) none (extend x)

def m (A : I → I → ℝ) (c x : I → ℝ) (i : I) := first A c i x / mass A c x

def M (A : I → I → ℝ) (c x : I → ℝ) (i j : I) := entry A c i j x / mass A c x

def axis (σ : I → Spin N) (i : I) : ℝ := (σ i).val 0

def expectation (H F : (I → Spin N) → ℝ) (σ : I → Spin N) :=
  FixedCenter.Large.Sign.average 0 (fun s => F s * Real.exp (H s)) σ /
  FixedCenter.Large.Sign.average 0 (fun s => Real.exp (H s)) σ

variable [AddCommGroup T] [Fintype T] [DecidableEq T]

def interaction (β : ℝ) (p : Site →+ T) (i j : T) : ℝ :=
  ∑ d : Fin 3, ((if i + p (Pi.single d 1) = j then β else 0) +
     if j + p (Pi.single d 1) = i then β else 0)

def action (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) :=
  β * torusEnergy p σ + h * ∑ i, (σ i).val 0

def field (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) :=
  m (interaction β p) (fun _ => h) (axis σ)

def conduct (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) :=
  M (interaction β p) (fun _ => h) (axis σ)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
