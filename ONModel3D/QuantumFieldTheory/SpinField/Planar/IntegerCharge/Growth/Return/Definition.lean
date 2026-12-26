module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return.Shift
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Dynamics.BirkhoffSum.NormedSpace

/-! An upper density along a sequence of prefixes suffices for an
invariant law on the space of free ultrafilters. Membership in a given
set of indices extends to a clopen set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return

open History Filter Scaling.FirstZero.Return
open scoped BoundedContinuousFunction

def Dense (E : Set ℕ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∃ᶠ n : ℕ in atTop, γ * n ≤ (History.count E 0 n : ℝ)

def sectionOf (E : Set ℕ) := {U : Tail | E ∈ U.val}

theorem section_clopen (E : Set ℕ) : IsClopen (sectionOf E) :=
  ⟨(ultrafilter_isClosed_basic E).preimage continuous_subtypeVal,
    (ultrafilter_isOpen_basic E).preimage continuous_subtypeVal⟩

def flag (E : Set ℕ) : Tail →ᵇ ℝ :=
  BoundedContinuousFunction.indicator (sectionOf E) (section_clopen E)

theorem flag_apply (E : Set ℕ) (U : Tail) :
    flag E U = (sectionOf E).indicator 1 U := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return
end
