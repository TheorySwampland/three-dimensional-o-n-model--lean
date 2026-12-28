module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Table

/-!
# The finite-table identity with total-motion errors

The compactly supported Ward test can use an edge potential with a
cutoff. It enters the same three-position sum as the affine reading.
The two errors are isolated before any statistical estimate.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

namespace Table

variable {α : Type*} [Fintype α] (D : Table α)

def positionSum (J : Jet) : ℝ := ∑ i, D.read i (J (D.pos i))

def pairSum (J : Jet) : ℝ :=
  (∑ i, ∑ j, D.readPair i j (two J (D.pos i) (D.pos j))) / 2

def tripleSum (J : Jet) (I : Flux) : ℝ :=
  (∑ i, ∑ j, ∑ k, D.readTriple i j k (three J I (D.pos i) (D.pos j) (D.pos k))) / 6

def pairError (J : Jet) : ℝ :=
  ∑ i, D.defectPair i (vertexChain J (D.pos i))

def tripleError (J : Jet) (H : Potential) : ℝ :=
  (∑ j, ∑ k, D.defectTriple j k (edgeChain J H (D.pos j) (D.pos k))) / 2

private theorem pair_total (J : Jet) :
    (∑ i, ∑ j, D.readPair i j (vertexChain J (D.pos i))) =
      -(∑ i, ∑ j, D.readPair i j (vertexChain J (D.pos j))) := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    D.pair_swap i j (first_swap _ _)

private theorem triple_total_left (J : Jet) (H : Potential) :
    (∑ i, ∑ j, ∑ k, D.readTriple i j k (edgeChain J H (D.pos i) (D.pos k))) =
      -(∑ i, ∑ j, ∑ k, D.readTriple i j k (edgeChain J H (D.pos j) (D.pos k))) := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => D.triple_swap i j k (edge_swap _ _ _ _)

private theorem triple_total_right (J : Jet) (H : Potential) :
    (∑ i, ∑ j, ∑ k, D.readTriple i j k (edgeChain J H (D.pos i) (D.pos j))) =
      ∑ i, ∑ j, ∑ k, D.readTriple i j k (edgeChain J H (D.pos j) (D.pos k)) := by
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => D.triple_cycle i j k (edge_cycle _ _ _ _)

theorem pair_decomposition (J : Jet) (H : Potential) :
    D.pairSum J = D.positionSum J + D.pairError J -
      (∑ i, ∑ j, D.readPair i j (faceBoundary (edgeChain J H (D.pos i) (D.pos j)))) / 2 := by
  have he (x y : Point 2) : two J x y = fun p q =>
      vertexChain J y p q - vertexChain J x p q - faceBoundary (edgeChain J H x y) p q :=
    funext fun p => funext fun q => two_primitive J H x y p q
  have hs : (∑ j, ∑ i, D.readPair i j (vertexChain J (D.pos j))) =
      ∑ i, ∑ j, D.readPair i j (vertexChain J (D.pos j)) := Finset.sum_comm
  simp only [pairSum, he, readPair_sub, pairError, defectPair, vertex_boundary,
    Finset.sum_sub_distrib, positionSum, D.pair_total, hs]
  ring

theorem triple_decomposition (J : Jet) (H : Potential) :
    D.tripleSum J (edgeFlux H) = D.tripleError J H +
      (∑ i, ∑ j, D.readPair i j (faceBoundary (edgeChain J H (D.pos i) (D.pos j)))) / 2 := by
  have he (x y z : Point 2) : three J (edgeFlux H) x y z = fun p q r =>
      edgeChain J H y z p q r - edgeChain J H x z p q r + edgeChain J H x y p q r :=
    funext fun p => funext fun q => funext fun r => three_primitive J H x y z p q r
  have hs : (∑ j, ∑ k, ∑ i, D.readTriple i j k (edgeChain J H (D.pos j) (D.pos k))) =
      ∑ i, ∑ j, ∑ k, D.readTriple i j k (edgeChain J H (D.pos j) (D.pos k)) :=
    Finset.sum_comm_cycle
  simp only [tripleSum, he, readTriple_sub, readTriple_add, tripleError, defectTriple,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, D.triple_total_left, D.triple_total_right, hs]
  ring

theorem assembly (J : Jet) (H : Potential) :
    D.pairSum J + D.tripleSum J (edgeFlux H) =
      D.positionSum J + D.pairError J + D.tripleError J H := by
  rw [D.pair_decomposition J H, D.triple_decomposition J H]
  ring

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
