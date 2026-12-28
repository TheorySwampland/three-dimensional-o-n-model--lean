module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Definition

/-!
# Cutting off a finite table by root and diameter

Passing from the full tuples to the sum at each root counts every
admissible tuple exactly once. The omitted contribution contains only
tuples with a long edge.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
open scoped Classical

variable {α : Type} [Fintype α] (T : Grid.Table α) (ν : Grid.Law)
    (y : α × Fin 2 → ℝ) (M : ℝ)

def close (n : ℕ) (i : Fin n → α) : Prop :=
  ∀ j k, Critical.Interaction.radius (T.pos (i j) - T.pos (i k)) ≤ M

def rooted (J : Jet) (I : Flux) (n : ℕ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑ i, if Grid.Included T M n i then
    atTuple T.pos ν T.signal T.velocity y J I n i else 0

def omitted (J : Jet) (I : Flux) (n : ℕ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑ i, if Function.Injective i ∧ ¬close T M n i then
    atTuple T.pos ν T.signal T.velocity y J I n i else 0

omit [Fintype α] in
theorem included_root {n : ℕ} (hn : 0 < n) (i : Fin n → α) (j : α) :
    Grid.Included { T with root := j } M n i ↔
      i ⟨0, hn⟩ = j ∧ Function.Injective i ∧ close T M n i := by
  simp [Grid.Included, close, hn]

theorem sum_root {n : ℕ} (hn : 0 < n) (i : Fin n → α) (a : ℝ) :
    (∑ j, if Grid.Included {T with root := j} M n i then a else 0) =
      if Function.Injective i ∧ close T M n i then a else 0 := by
  simp_rw [included_root T M hn, ite_and]
  simp

theorem root_decomposition (J : Jet) {I : Flux} (hI : ClosedFlux I)
    {n : ℕ} (hn : 0 < n) :
    (∑ j, rooted {T with root := j} ν y M J I n) + omitted T ν y M J I n =
      total T.pos ν T.signal T.velocity y J I n := by
  obtain ⟨H, hH, rfl⟩ : ∃ H : Potential, (∀ u v, H v u = -H u v) ∧ I = edgeFlux H :=
    ⟨_, (hI.potential 0).2, (hI.potential 0).1.symm⟩
  simp only [rooted, omitted, total]
  rw [← Finset.mul_sum, ← mul_add, Finset.sum_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_root T M hn i]
  by_cases hi : Function.Injective i
  · by_cases hc : close T M n i <;> simp [hi, hc]
  · rw [tuple_distinct T.pos ν T.signal T.velocity y J hH i hi]
    simp

def defect (J : Jet) (I : Flux) : ℝ := omitted T ν y M J I 2 + omitted T ν y M J I 3

theorem root_pair_triple (J : Jet) {I : Flux} (hI : ClosedFlux I) :
    let D := Table.ofPosterior T.pos ν T.signal T.velocity y
    (∑ j, (rooted {T with root := j} ν y M J I 2 +
      rooted {T with root := j} ν y M J I 3)) + defect T ν y M J I =
      D.pairSum J + D.tripleSum J I := by
  rw [defect, Finset.sum_add_distrib, add_add_add_comm,
    root_decomposition T ν y M J hI (by decide : 0 < 2),
    root_decomposition T ν y M J hI (by decide : 0 < 3), total_two, total_three]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
