module

public import ONModel3D.StatisticalMechanics.Cylinder.Characteristic.Definition
import Mathlib.Tactic

/-! Full-spin linear tests restricted to the transverse Gaussian coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic

open Finset MeasureTheory Filter
open Mehler (Label)
open Reading (Pair Full)
open scoped Topology Matrix InnerProductSpace BoundedContinuousFunction

variable {N : ℕ+} {S : Finset Label} {ρ : ℝ} {r R : ℕ}

theorem tangent_apply (a : SpinSpace N) (i : Fin N) :
    tangent a i = if 0 < i then a i else 0 := by
  by_cases h : 0 < i <;> simp [tangent, Chart.pack, h, Reading.cut]

theorem tangent_eq (a : SpinSpace N) :
    tangent a = a - a 0 • (Direction.north N).val := by
  apply PiLp.ext
  intro i
  rcases (Fin.zero_le i).eq_or_lt with h | h
  · subst i
    simp [tangent_apply, Direction.north_apply]
  simp [tangent_apply, Direction.north_apply, h, h.ne']

theorem inner_pack (a : SpinSpace N) (x : Rotor.Field N) :
    ⟪a, Chart.pack (x, 0)⟫_ℝ = Reading.cut a ⬝ᵥ x := by
  let _ : Unique {i : Fin N // ¬0 < i} :=
    ⟨⟨⟨0, lt_irrefl _⟩⟩, fun i => Subtype.ext (le_antisymm (le_of_not_gt i.property)
      (Fin.zero_le _))⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct,
    ← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < i),
    Fintype.sum_unique (ι := {i : Fin N // ¬0 < i})]
  change _ + a 0 * (Chart.pack (x, 0) 0) = _
  rw [Chart.pack_zero, mul_zero, add_zero, dotProduct]
  exact sum_congr rfl fun j _ => by rw [Chart.pack_axis]; rfl

theorem tangent_inner (a b : SpinSpace N) :
    ⟪tangent a, tangent b⟫_ℝ = Reading.cut a ⬝ᵥ Reading.cut b := by
  rw [tangent, tangent, inner_pack, Reading.cut_pack]

theorem tangent_norm (a : SpinSpace N) :
    ‖tangent a‖ ^ 2 = Reading.cut a ⬝ᵥ Reading.cut a := by
  rw [← real_inner_self_eq_norm_sq, tangent_inner]

theorem pair_insert (a : Pair N) (p : Mehler.Index N → ℝ) :
    pair a (Observe.insertPair p) = Reading.flatten a ⬝ᵥ p := by
  simp only [pair, Observe.insertPair, inner_pack, dotProduct, Fintype.sum_sum_type]
  rfl

theorem flatten_dot (a b : Pair N) :
    Reading.flatten a ⬝ᵥ Reading.flatten b =
      ⟪tangent a.1, tangent b.1⟫_ℝ + ⟪tangent a.2, tangent b.2⟫_ℝ := by
  simp only [tangent_inner, dotProduct, Fintype.sum_sum_type]
  rfl

theorem mode_eq (r R : ℕ) (k : Label) (a b : Pair N) :
    mode r R k a b =
      Mehler.variance (Mehler.half r k.val) (Mehler.half R k.val) *
        (Reading.flatten a ⬝ᵥ Reading.flatten a + Reading.flatten b ⬝ᵥ Reading.flatten b) +
      2 * Mehler.cross (Mehler.half r k.val) (Mehler.half R k.val) *
        (Reading.flatten a ⬝ᵥ Reading.flatten b) := by
  simp only [mode, arc, flatten_dot, real_inner_self_eq_norm_sq]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic
end
