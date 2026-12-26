module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Definition

/-! Extend the two units away from the active sites. At any separated
external label this changes a prescribed unit by just one fixed factor,
independent of the number of rings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open Free (Dose Legs edge)

variable {K : Type} [Fintype K]

def Outside (ν : State) (r : Dose) (a b : Site → ℝ) (i : Site) :=
  r i = 0 ∧ ∀ j, r j ≠ 0 → edge ν i j ≤ a i * b j / 4

open scoped Classical in
def extend (ν : State) (r : Dose) (a b : Site → ℝ) (U : ℝ) (i : Site) : ℝ :=
  if r i ≠ 0 then a i else growth U *
    (if Outside ν r a b i then a i else a i + ∑ j ∈ r.support, 4 * edge ν i j / b j)

def Link (ν : State) (f : K → Dose) (a b : Site → ℝ) (i j : Site) : Prop :=
  (∀ k, f k i = 0 ∨ f k j = 0) ∧
    (total f Finset.univ i ≠ 0 ∨ total f Finset.univ j ≠ 0 ∨ edge ν i j ≤ a i * b j / 4)

structure Visible (ν : State) (r : Dose) (a b : Site → ℝ) (P N : Legs) : Prop where
  left : ∀ i ∈ P, Outside ν r a b i.2
  right : ∀ j ∈ N, Outside ν r b a j.2
  plain : ∀ i ∈ P, ∀ j ∈ N, i.1 = j.1 → edge ν i.2 j.2 ≤ a i.2 * b j.2 / 4

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer
end
