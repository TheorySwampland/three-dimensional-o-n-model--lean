module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Retained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Support.Boundary

/-! The rigid error needs only the antisymmetric defects. In particular,
the row estimates need no separate comparison of coincident second
derivatives on two different posterior spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Mesh Mesh.Chain Posterior
open Mesh.Root (Trim)
open Mesh.Chain.Detector (joint)

variable {I : Type} [Fintype I] {ν : Grid.Law}
    {T : Grid.Table (I ⊕ Fin 2)} {u : Test} {m : ℝ}

def vertexTerm (ν : Grid.Law) (T : Grid.Table (I ⊕ Fin 2)) (u : Test) (m : ℝ)
    (j : I ⊕ Fin 2) (p : Sample (I ⊕ Fin 2)) : ℝ :=
  (observedTable T ν p).defectPair j (vertexChain (motion u) (T.pos j)) *
    (product T p - m)

def edgeTerm (ν : Grid.Law) (T : Grid.Table (I ⊕ Fin 2)) (u : Test) (m : ℝ)
    (j k : I ⊕ Fin 2) (p : Sample (I ⊕ Fin 2)) : ℝ :=
  (observedTable T ν p).defectTriple j k
    (edgeChain (motion u) (Flux.cutLine u.stream) (T.pos j) (T.pos k)) *
      (product T p - m)

theorem vertex_off {j : I ⊕ Fin 2} (hj : T.pos j ∉ Support.active u)
    (p : Sample (I ⊕ Fin 2)) : vertexTerm ν T u m j p = 0 := by
  rw [vertexTerm, (observedTable T ν p).pair_defect j (vertex_pair _ _)]
  simp only [vertexChain, Support.off_jet hj, first_zero, zero_mul, Finset.sum_const_zero]

theorem edge_off {j k : I ⊕ Fin 2} (hj : T.pos j ∉ Support.active u)
    (hk : T.pos k ∉ Support.active u) (p : Sample (I ⊕ Fin 2)) :
    edgeTerm ν T u m j k p = 0 := by
  rw [edgeTerm, (observedTable T ν p).triple_defect j k (edge_triple _ _ _ _)]
  simp only [edgeChain, meanPair, Support.off_jet hj, Support.off_jet hk,
    Support.off_line hj, zero_add, smul_zero, second_zero, zero_mul, sub_zero,
    Finset.sum_const_zero]

theorem edge_diag (j : I ⊕ Fin 2) (p : Sample (I ⊕ Fin 2)) :
    edgeTerm ν T u m j j p = 0 := by
  rw [edgeTerm, (observedTable T ν p).triple_defect j j (edge_triple _ _ _ _)]
  simp only [edgeChain_diag _ (Flux.cutLine_swap u.stream), zero_mul, Finset.sum_const_zero]

/-- The price can vary with each vertex and with each pair of distinct
vertices. Only rows meeting the active region require an estimate. -/
theorem rigid_of_defect {E : I ⊕ Fin 2 → ℝ} {F : I ⊕ Fin 2 → I ⊕ Fin 2 → ℝ}
    (hE : ∀ j, 0 ≤ E j) (hF : ∀ j k, 0 ≤ F j k)
    (hv : ∀ j, T.pos j ∈ Support.active u →
      MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (vertexTerm ν T u m j) (E j))
    (he : ∀ j k, j ≠ k → T.pos j ∈ Support.active u ∨ T.pos k ∈ Support.active u →
      MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (edgeTerm ν T u m j k) (F j k)) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (rigidTest ν T u m)
      ((∑ j, E j) + (∑ j, ∑ k, F j k) / 2) := by
  have hp (j : I ⊕ Fin 2) :
      MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (vertexTerm ν T u m j) (E j) := by
    by_cases hj : T.pos j ∈ Support.active u
    · exact hv j hj
    exact (MeanAbs.zero (hE j)).congr (fun p => (vertex_off hj p).symm)
  have ht (j k : I ⊕ Fin 2) :
      MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (edgeTerm ν T u m j k) (F j k) := by
    by_cases h : j = k
    · subst k
      exact (MeanAbs.zero (hF j j)).congr (fun p => (edge_diag j p).symm)
    by_cases ha : T.pos j ∈ Support.active u ∨ T.pos k ∈ Support.active u
    · exact he j k h ha
    exact (MeanAbs.zero (hF j k)).congr
      (fun p => (edge_off (not_or.mp ha).1 (not_or.mp ha).2 p).symm)
  have hv' := MeanAbs.sum_price (s := Finset.univ) (f := fun p j => vertexTerm ν T u m j p)
    (b := E) (fun j _ => hp j)
  have he' := MeanAbs.sum_price (s := Finset.univ)
    (f := fun p j => ∑ k, edgeTerm ν T u m j k p) (b := fun j => ∑ k, F j k)
    (fun j _ => MeanAbs.sum_price (f := fun p k => edgeTerm ν T u m j k p)
      (fun k _ => ht j k))
  refine (hv'.add (he'.div two_pos)).congr ?_
  intro p
  simp only [rigidTest, rigidError, Table.pairError, Table.tripleError, add_mul,
    div_mul_eq_mul_div, Finset.sum_mul]
  rfl

theorem rigid_of_uniform {E F : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hv : ∀ j, T.pos j ∈ Support.active u →
      MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (vertexTerm ν T u m j) E)
    (he : ∀ j k, j ≠ k → T.pos j ∈ Support.active u ∨ T.pos k ∈ Support.active u →
      MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (edgeTerm ν T u m j k) F) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (rigidTest ν T u m)
      (Fintype.card (I ⊕ Fin 2) * E + (Fintype.card (I ⊕ Fin 2) : ℝ) ^ 2 * F / 2) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq, mul_assoc] using
    rigid_of_defect (fun _ => hE) (fun _ _ => hF) hv he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
