module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Defect

/-! Comparison with an ordered local table. Subtract the mixed rows
before using the alternating collision identity, so no acceleration
difference appears in the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Mesh Mesh.Chain Posterior
open Mesh.Root (Trim)
open Mesh.Chain.Detector (joint)

variable {I J : Type} [Fintype I] [Fintype J]

theorem replace_pair (D : Table I) {G : Table J} (V : Ordered G)
    (i : I) (j : J) {A : PairForm} (hA : PairChain A) :
    D.defectPair i A = ∑ a, ∑ b, A (probe a) (probe b) *
      (D.pairRow i a b - G.pairRow j a b + V.totalPair j a b) := by
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← D.pair_defect i hA, ← G.pair_defect j hA, ← V.pair_defect j hA, sub_add_cancel]

theorem replace_triple (D : Table I) {G : Table J} (V : Ordered G)
    (i l : I) (j k : J) (hjk : j ≠ k) {A : TripleForm} (hA : TripleChain A) :
    D.defectTriple i l A = ∑ a, ∑ b, ∑ c, A (probe a) (probe b) (probe c) *
      (D.tripleRow i l a b c - G.tripleRow j k a b c + V.totalTriple j k a b c) := by
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← D.triple_defect i l hA, ← G.triple_defect j k hA, ← V.triple_defect j k hjk hA,
    sub_add_cancel]

variable {ν : Grid.Law} {T : Grid.Table (I ⊕ Fin 2)} {S : Grid.Table J}
    {e : J ↪ I ⊕ Fin 2} {u : Test} {m C K E : ℝ}

theorem vertex_of_trim (V : ∀ p, Ordered (observedTable S ν (Trim.restrict e p)))
    (j : J)
    (hc : ∀ a b, |vertexChain (motion u) (T.pos (e j)) (probe a) (probe b)| ≤ C)
    (hp : ∀ a b, MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (fun p => ((observedTable T ν p).pairRow (e j) a b -
      (observedTable S ν (Trim.restrict e p)).pairRow j a b) * (product T p - m)) K)
    (hs : ∀ a b, MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (fun p => (V p).totalPair j a b * (product T p - m)) E) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (vertexTerm ν T u m (e j)) (36 * C * (K + E)) := by
  let f (p : Sample (I ⊕ Fin 2)) (a b : Chain.Label) :=
    vertexChain (motion u) (T.pos (e j)) (probe a) (probe b) *
      (((observedTable T ν p).pairRow (e j) a b -
        (observedTable S ν (Trim.restrict e p)).pairRow j a b) * (product T p - m) +
          (V p).totalPair j a b * (product T p - m))
  have h (a b) : MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (fun p => f p a b) (C * (K + E)) :=
    ((hp a b).add (hs a b)).mul (hc a b)
  have hh := MeanAbs.sum (u := fun p a => ∑ b, f p a b)
    (fun a => MeanAbs.sum (u := fun p b => f p a b) (h a))
  rw [show 36 * C * (K + E) = Fintype.card Chain.Label * (Fintype.card Chain.Label * (C * (K + E)))
    by norm_num [Chain.Label]; ring]
  refine hh.congr ?_
  intro p
  rw [vertexTerm, replace_pair _ (V p) (e j) j (vertex_pair _ _)]
  simp only [Finset.sum_mul, f, mul_assoc, add_mul]

theorem edge_of_trim (V : ∀ p, Ordered (observedTable S ν (Trim.restrict e p)))
    (j k : J) (hjk : j ≠ k)
    (hc : ∀ a b c, |edgeChain (motion u) (Flux.cutLine u.stream) (T.pos (e j)) (T.pos (e k))
      (probe a) (probe b) (probe c)| ≤ C)
    (hp : ∀ a b c, MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (fun p => ((observedTable T ν p).tripleRow (e j) (e k) a b c -
      (observedTable S ν (Trim.restrict e p)).tripleRow j k a b c) * (product T p - m)) K)
    (hs : ∀ a b c, MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (fun p => (V p).totalTriple j k a b c * (product T p - m)) E) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (edgeTerm ν T u m (e j) (e k)) (216 * C * (K + E)) := by
  let f (p : Sample (I ⊕ Fin 2)) (a b c : Chain.Label) :=
    edgeChain (motion u) (Flux.cutLine u.stream) (T.pos (e j)) (T.pos (e k))
      (probe a) (probe b) (probe c) *
      (((observedTable T ν p).tripleRow (e j) (e k) a b c -
        (observedTable S ν (Trim.restrict e p)).tripleRow j k a b c) * (product T p - m) +
          (V p).totalTriple j k a b c * (product T p - m))
  have h (a b c) : MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (fun p => f p a b c) (C * (K + E)) :=
    ((hp a b c).add (hs a b c)).mul (hc a b c)
  have hh := MeanAbs.sum (u := fun p a => ∑ b, ∑ c, f p a b c)
    (fun a => MeanAbs.sum (u := fun p b => ∑ c, f p a b c)
      (fun b => MeanAbs.sum (u := fun p c => f p a b c) (h a b)))
  rw [show 216 * C * (K + E) = Fintype.card Chain.Label *
    (Fintype.card Chain.Label * (Fintype.card Chain.Label * (C * (K + E)))) by norm_num [Chain.Label]; ring]
  refine hh.congr ?_
  intro p
  rw [edgeTerm, replace_triple _ (V p) (e j) (e k) j k hjk (edge_triple _ _ _ _)]
  simp only [Finset.sum_mul, f, mul_assoc, add_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
