module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Collision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Assembly

/-!
# Finite-table errors from derivatives of the total rigid motion

A potential suffices even when long edges have been removed. A single
motion derivative is read at a vertex. Two motion derivatives are read
at distinct endpoints of an edge.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

variable {α : Type*} [Fintype α] {D : Table α}

theorem edgeChain_diag (J : Jet) {H : Potential} (hH : ∀ x y, H y x = -H x y)
    (x : Point 2) (p q r : Probe) : edgeChain J H x x p q r = 0 := by
  linarith only [edge_reverse J hH x x p q r]

namespace Ordered

variable (U : Ordered D)

theorem error_pair (J : Jet) :
    D.pairError J = ∑ j, ∑ a, ∑ b, vertexChain J (D.pos j) (probe a) (probe b) *
      U.totalPair j a b :=
  Finset.sum_congr rfl fun j _ => U.pair_defect j (vertex_pair _ _)

theorem error_triple (J : Jet) {H : Potential} (hH : ∀ x y, H y x = -H x y) :
    D.tripleError J H = (∑ j, ∑ k, ∑ a, ∑ b, ∑ c,
      edgeChain J H (D.pos j) (D.pos k) (probe a) (probe b) (probe c) * U.totalTriple j k a b c) /
        2 := by
  rw [Table.tripleError]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hj : j = k
  · subst k
    rw [D.triple_defect j j (edge_triple _ _ _ _)]
    simp only [edgeChain_diag J hH, zero_mul, Finset.sum_const_zero]
  exact U.triple_defect j k hj (edge_triple _ _ _ _)

variable {U : Ordered D} {J : Jet} {H : Potential} {e f : ℝ}

/-- Only rows supported by nonzero coefficients need a motion estimate. -/
def VertexError (U : Ordered D) (J : Jet) (e : ℝ) : Prop :=
  ∀ j a b, |vertexChain J (D.pos j) (probe a) (probe b) * U.totalPair j a b| ≤ e

def EdgeError (U : Ordered D) (J : Jet) (H : Potential) (f : ℝ) : Prop :=
  ∀ j k, j ≠ k → ∀ a b c,
    |edgeChain J H (D.pos j) (D.pos k) (probe a) (probe b) (probe c) *
      U.totalTriple j k a b c| ≤ f

private theorem sum_bound {β : Type*} [Fintype β] {g : β → ℝ}
    (h : ∀ i, |g i| ≤ e) : |∑ i, g i| ≤ Fintype.card β * e := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq ?_)
  simp

theorem VertexError.bound (h : U.VertexError J e) :
    |D.pairError J| ≤ 36 * Fintype.card α * e := by
  rw [U.error_pair J]
  refine (sum_bound fun j => sum_bound fun a => sum_bound fun b => h j a b).trans_eq ?_
  norm_num [Label]
  ring

theorem EdgeError.bound (h : U.EdgeError J H f) (hf : 0 ≤ f)
    (hH : ∀ x y, H y x = -H x y) :
    |D.tripleError J H| ≤ 108 * (Fintype.card α : ℝ) ^ 2 * f := by
  rw [U.error_triple J hH, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hh (j k : α) (a b c : Label) :
      |edgeChain J H (D.pos j) (D.pos k) (probe a) (probe b) (probe c) *
        U.totalTriple j k a b c| ≤ f := by
    by_cases hj : j = k
    · subst k
      simpa only [edgeChain_diag J hH, zero_mul, abs_zero] using hf
    exact h j k hj a b c
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  refine (sum_bound fun j => sum_bound fun k => sum_bound fun a =>
    sum_bound fun b => sum_bound fun c => hh j k a b c).trans_eq ?_
  norm_num [Label]
  ring

theorem error_bound (hH : ∀ x y, H y x = -H x y)
    (hp : U.VertexError J e) (ht : U.EdgeError J H f) (hf : 0 ≤ f) :
    |D.pairSum J + D.tripleSum J (edgeFlux H) - D.positionSum J| ≤
      36 * Fintype.card α * e + 108 * (Fintype.card α : ℝ) ^ 2 * f := by
  rw [D.assembly, add_assoc, add_sub_cancel_left]
  exact (abs_add_le _ _).trans (add_le_add hp.bound (ht.bound hf hH))

theorem exact_of_zero (hH : ∀ x y, H y x = -H x y)
    (hp : ∀ j a b, U.totalPair j a b = 0)
    (ht : ∀ j k, j ≠ k → ∀ a b c, U.totalTriple j k a b c = 0) :
    D.pairSum J + D.tripleSum J (edgeFlux H) = D.positionSum J := by
  have h₁ : U.VertexError J 0 := by
    intro j a b
    rw [hp, mul_zero, abs_zero]
  have h₂ : U.EdgeError J H 0 := by
    intro j k hj a b c
    rw [ht j k hj, mul_zero, abs_zero]
  have hr := error_bound hH h₁ h₂ le_rfl
  simpa only [mul_zero, add_zero, abs_nonpos_iff, sub_eq_zero] using hr

end Ordered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
