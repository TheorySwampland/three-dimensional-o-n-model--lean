module

public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Definition
import Mathlib.Tactic

/-! Indexing the insertion windows in the two diagonal directions.
The centers may move by four times the initial order of difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab

open Filter MeasureTheory Stationary
open FixedCenter.Large
open scoped Topology ComplexConjugate InnerProductSpace

variable {N L : ℕ+} {β : ℝ} {m n k d a u : ℕ}

open Diagonal

abbrev Label (a : ℕ) := Bool × Fin (2 * a)

def Near (rev : Bool) (k d : ℕ) (s : Label a → Diagonal.Site L) : Prop :=
  ∀ i, ∃ z : ℤ, |z| ≤ 4 * (k:ℤ) ∧
    level rev (s i) =
      (if i.1 then ↑(L.val / 2 + 2*k) else 0) +
      (if rev then -↑(i.2.val*d) else ↑(i.2.val*d)) + (z : ZMod L.val)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab
end
