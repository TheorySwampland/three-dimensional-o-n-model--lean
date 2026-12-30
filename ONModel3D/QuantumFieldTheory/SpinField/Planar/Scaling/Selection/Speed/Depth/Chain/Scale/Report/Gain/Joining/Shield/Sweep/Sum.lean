module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Witness
import Mathlib.Tactic.Linarith

/-! Finite sums of witness weights. A union costs
at most the sum of its parts, even when different descriptions
give the same set of tasks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep

open Finset Function
open scoped Classical

variable {T : Type} {s : State T} {i : T} {θ : ℝ} {W : State T → ℝ}

variable {R U : Type} [DecidableEq R] {ρ : ℝ}

theorem union_cost {p : R → ℝ} (hp : ∀ x, 0 ≤ p x) (A B : Finset R) :
    ∑ x ∈ A ∪ B, p x ≤ (∑ x ∈ A, p x) + ∑ x ∈ B, p x := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun x _ => hp x)

theorem list_cost {p : R → ℝ} (hp : ∀ x, 0 ≤ p x) (A : Finset U) (L : U → Finset R) :
    ∑ x ∈ A.biUnion L, p x ≤ ∑ y ∈ A, ∑ x ∈ L y, p x := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert y A hy ih =>
    rw [biUnion_insert,sum_insert hy]
    exact (union_cost hp _ _).trans (add_le_add le_rfl ih)

theorem image_cost {p : R → ℝ} (hp : ∀ x, 0 ≤ p x) (A : Finset U) (f : U → R) :
    ∑ x ∈ A.image f, p x ≤ ∑ y ∈ A, p (f y) := by
  have he : A.image f = A.biUnion (fun y => {f y}) := by
    ext x
    simp [eq_comm]
  rw [he]
  simpa only [sum_singleton] using list_cost hp A (fun y => {f y})

def cost (C : Finset (Witness T)) (ρ : ℝ) := ∑ w ∈ C, ρ^w.tips

theorem cost_nonneg (hρ : 0 ≤ ρ) (C : Finset (Witness T)) : 0 ≤ cost C ρ :=
  sum_nonneg fun _ _ => pow_nonneg hρ _

theorem cost_union (hρ : 0 ≤ ρ) (A B : Finset (Witness T)) :
    cost (A ∪ B) ρ ≤ cost A ρ + cost B ρ :=
  union_cost (p := fun w : Witness T => ρ^w.tips) (fun _ => pow_nonneg hρ _) A B

theorem cost_list (hρ : 0 ≤ ρ) (A : Finset U) (L : U → Finset (Witness T)) :
    cost (A.biUnion L) ρ ≤ ∑ i ∈ A, cost (L i) ρ :=
  list_cost (p := fun w : Witness T => ρ^w.tips) (fun _ => pow_nonneg hρ _) A L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep
end
