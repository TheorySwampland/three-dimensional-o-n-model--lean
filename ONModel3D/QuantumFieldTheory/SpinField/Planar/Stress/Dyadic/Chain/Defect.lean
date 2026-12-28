module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Action

/-!
# Reading the bracket and isolating the collision terms
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

theorem sum_move {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ i, ∑ a, ∑ b, ∑ c, f i a b c) = ∑ a, ∑ b, ∑ c, ∑ i, f i a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm_cycle.symm

namespace Table

variable {α : Type*} (D : Table α)

theorem read_boundary (j : α) {T : PairForm} (h : PairChain T) :
    D.read j (boundary T) = (∑ a, ∑ b, T (probe a) (probe b) *
      D.read j (bracket (probe a) (probe b))) / 2 := by
  have he (p : Probe) := boundary_bracket h p
  simp only [read, he, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_comm_cycle]
  simp only [mul_assoc]

theorem read_face (j k : α) {T : TripleForm} (h : TripleChain T) :
    D.readPair j k (faceBoundary T) = (∑ a, ∑ b, ∑ c,
      T (probe a) (probe b) (probe c) *
        (D.pairAt j k (bracket (probe a) (probe b)) (probe c) -
          D.pairAt j k (probe c) (bracket (probe a) (probe b)))) / 2 := by
  have hm (F : Label → Label → Label → Label → Label → ℝ) :
      (∑ i, ∑ l, ∑ a, ∑ b, ∑ c, F i l a b c) =
        ∑ a, ∑ b, ∑ c, ∑ i, ∑ l, F i l a b c := by
    have hh (i : Label) := sum_move (F i)
    simp_rw [hh]
    rw [sum_move]
  simp only [readPair, face_bracket h, pairAt, div_mul_eq_mul_div, ← Finset.sum_div,
    Finset.sum_mul]
  rw [hm]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc, sub_mul]

variable [Fintype α]

/-- The rows are tested only after alternation in the rigid labels. -/
def pairRow (j : α) (a b : Label) : ℝ :=
  (∑ i, D.pairAt i j (probe a) (probe b)) - D.read j (bracket (probe a) (probe b)) / 2

def tripleRow (j k : α) (a b c : Label) : ℝ :=
  (∑ i, D.tripleAt i j k (probe a) (probe b) (probe c)) -
    (D.pairAt j k (bracket (probe a) (probe b)) (probe c) -
      D.pairAt j k (probe c) (bracket (probe a) (probe b))) / 2

theorem pair_defect (j : α) {T : PairForm} (h : PairChain T) :
    D.defectPair j T = ∑ a, ∑ b, T (probe a) (probe b) * D.pairRow j a b := by
  simp only [defectPair, D.readPair_global _ _ h, D.read_boundary _ h, pairRow,
    mul_sub, Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum, ← mul_div_assoc]
  rw [← Finset.sum_comm_cycle]

theorem triple_defect (j k : α) {T : TripleForm} (h : TripleChain T) :
    D.defectTriple j k T =
      ∑ a, ∑ b, ∑ c, T (probe a) (probe b) (probe c) * D.tripleRow j k a b c := by
  simp only [defectTriple, D.readTriple_global _ _ _ h, D.read_face _ _ h, tripleRow,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.mul_sum, ← mul_div_assoc]
  rw [sum_move]

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
