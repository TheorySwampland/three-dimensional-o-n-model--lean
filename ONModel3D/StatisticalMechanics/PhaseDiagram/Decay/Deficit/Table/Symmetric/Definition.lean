module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Base.Tensor
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators

/-! Symmetrized tables and the bilinear operator bound of one slot against the
other slots, non-gaussianity/slow/stitch.md (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric

open Finset

open Tensor

variable {ι ρ I V : Type}

/-- The operator bound of the slot `a` against the other slots. -/
def OpBound [DecidableEq ι] [Fintype ι] [Fintype V] (a : ι) (A : (ι → V) → ℝ) (δ : ℝ) : Prop :=
  ∀ (u : V → ℝ) (t : ({i // i ≠ a} → V) → ℝ),
    |∑ v, ∑ y, slot a A v y * u v * t y| ≤
      δ * Real.sqrt (∑ v, u v ^ 2) * Real.sqrt (∑ y, t y ^ 2)

/-- The average of a table over all permutations of the slots. -/
def symmetrize [DecidableEq ι] [Fintype ι] (T : (ι → V) → ℝ) (x : ι → V) : ℝ :=
  (∑ π : Equiv.Perm ι, T fun i => x (π i)) / ((Fintype.card ι).factorial : ℝ)

/-- The tensor power with the factors `I` of a table with the slots `ρ`. -/
def power [Fintype I] (A : (ρ → V) → ℝ) (x : I × ρ → V) : ℝ := ∏ i, A fun a => x (i, a)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric
end
