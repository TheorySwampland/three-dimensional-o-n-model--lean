module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy
import Mathlib.Tactic.Linarith

/-! The local comparison tests both records against a single law.
Only the second record needs domination on its entire box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset Reference Carrier
open Meet.Reading (project)
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type}

/-- Read the first a layers on a full configuration, including layer zero. -/
def partialField (f : ∀ k, Word A k → ℝ) (a : ℕ) (x : Site → A) : ℝ :=
  ∑ k ∈ range (a + 1), f k ((box k).restrict x)

variable [Nonempty A] {R : ℕ}

/-- Center a local word at i inside a larger reported box. -/
def slice (i : Site) (m : ℕ) (x : Word A R) : Word A m :=
  (box m).restrict (Reference.shift i (Carrier.extend x))

/-- Sum of the truncated potential on all sites of the summation cube. -/
def windowField (f : ∀ k, Word A k → ℝ) (a n : ℕ) (x : Word A R) : ℝ :=
  ∑ i ∈ box n, partialField f a (Reference.shift i (Carrier.extend x))

variable [Fintype A] [MeasurableSpace A]

/-- Domination of the first marginal on the local words, with a single
factor for all translates. -/
def LocalRows (p : Letters A) (m n : ℕ) (D : ℝ) (ξ : Word A R → Word A R → ℝ) : Prop :=
  ∀ i ∈ box n, ∀ y : Word A m,
    ∑ x with slice i m x = y, ∑ z, ξ x z ≤ D * entries p (box m) y

/-- A single-law lower bound for the log ratio on a matching pair.
The input width a is the retained radius of the potential. -/
def Trial (p : Letters A) (f : ∀ k, Word A k → ℝ) (a m r n R : ℕ) (ε : ℝ) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∀ ξ : Word A R → Word A R → ℝ, (∀ x z, 0 ≤ ξ x z) →
    (∀ x z, ξ x z ≠ 0 →
      project (S := box R \ box r) sdiff_subset x = project sdiff_subset z) →
    (∀ z, ∑ x, ξ x z ≤ D * entries p (box R) z) → LocalRows p m n D ξ →
    pairCost ξ (fun x z => ε < windowField f a n x - windowField f a n z -
      Real.log (entries p (box R) x / entries p (box R) z)) ≤ D * ε

omit [Fintype A] [MeasurableSpace A] in
theorem slice_energy_word {i : Site} {m : ℕ} (h : StatisticalMechanics.move i (box m) ⊆ box R)
    (x : Word A R) : slice i m x = energy_word h x := by
  funext j
  change Carrier.extend x (i + j.val) = _
  have hi : i + j.val ∈ box R := h ((StatisticalMechanics.mem_move i j.val).mpr j.property)
  rw [Carrier.extend, dite_eq_left hi]
  rfl

omit [Fintype A] [MeasurableSpace A] in
theorem slice_shift {i : Site} {m : ℕ} (h : StatisticalMechanics.move i (box m) ⊆ box R)
    (x : Site → A) : slice i m ((box R).restrict x) = (box m).restrict (Reference.shift i x) := by
  rw [slice_energy_word h]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
