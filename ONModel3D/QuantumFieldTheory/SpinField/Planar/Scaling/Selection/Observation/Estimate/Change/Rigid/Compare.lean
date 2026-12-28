module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Compare

/-! # Control alternating vertex and edge terms with marked row estimates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Posterior
open Mesh.Chain (MeanAbs observedTable Jet Potential)
open Mesh.Chain.Detector (joint)
open Mesh.Root (Trim Nets)
open Response.Probe (Sample Bounds normal unitMixed)
open Equator.Trace.Source.Local
open Stress.Fixed.Construction.Response
open Response.Price (centerTV motionSlots dimension_le card_le_dimension Slot slot_probe slot_bracket)

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table I} {U : Grid.Table J} {e : J ↪ I}
    {b : Spacing} {u : Set (Point 2)} {h a B m D R w E G : ℝ} {n ρ : ℕ}
    {η : Fin ρ ↪ I × Fin 2}

open Mesh.Chain

variable {V : Jet} {H : Potential} {C K F : ℝ}

def vertexTerm (ν : Grid.Law) (T : Grid.Table I) (V : Jet) (η : Fin ρ ↪ I × Fin 2) (m : ℝ)
    (j : I) (p : Sample I) : ℝ :=
  (observedTable T ν p).defectPair j (vertexChain V (T.pos j)) *
    Report.mark T η m p

def edgeTerm (ν : Grid.Law) (T : Grid.Table I) (V : Jet) (H : Potential) (η : Fin ρ ↪ I × Fin 2) (m : ℝ)
    (j k : I) (p : Sample I) : ℝ :=
  (observedTable T ν p).defectTriple j k
    (edgeChain V H (T.pos j) (T.pos k)) *
      Report.mark T η m p

theorem vertex_of_trim (W : ∀ p, Ordered (observedTable U ν (Trim.restrict e p)))
    (j : J)
    (hc : ∀ a b, |vertexChain V (T.pos (e j)) (probe a) (probe b)| ≤ C)
    (hp : ∀ a b, MeanAbs (joint ν I).toMeasure (fun p => ((observedTable T ν p).pairRow (e j) a b -
      (observedTable U ν (Trim.restrict e p)).pairRow j a b) * Report.mark T η m p) K)
    (hs : ∀ a b, MeanAbs (joint ν I).toMeasure (fun p => (W p).totalPair j a b * Report.mark T η m p) E) :
    MeanAbs (joint ν I).toMeasure (vertexTerm ν T V η m (e j)) (36 * C * (K + E)) := by
  let f (p : Sample I) (a b : Chain.Label) :=
    vertexChain V (T.pos (e j)) (probe a) (probe b) *
      (((observedTable T ν p).pairRow (e j) a b -
        (observedTable U ν (Trim.restrict e p)).pairRow j a b) * Report.mark T η m p +
          (W p).totalPair j a b * Report.mark T η m p)
  have h (a b) : MeanAbs (joint ν I).toMeasure (fun p => f p a b) (C * (K + E)) :=
    ((hp a b).add (hs a b)).mul (hc a b)
  have hh := MeanAbs.sum (u := fun p a => ∑ b, f p a b)
    (fun a => MeanAbs.sum (u := fun p b => f p a b) (h a))
  rw [show 36 * C * (K + E) = Fintype.card Chain.Label * (Fintype.card Chain.Label * (C * (K + E)))
    by norm_num [Chain.Label]; ring]
  refine hh.congr ?_
  intro p
  rw [vertexTerm, Probe.replace_pair _ (W p) (e j) j (vertex_pair _ _)]
  simp only [Finset.sum_mul, f, mul_assoc, add_mul]

theorem edge_of_trim (W : ∀ p, Ordered (observedTable U ν (Trim.restrict e p)))
    (j k : J) (hjk : j ≠ k)
    (hc : ∀ a b c, |edgeChain V H (T.pos (e j)) (T.pos (e k))
      (probe a) (probe b) (probe c)| ≤ C)
    (hp : ∀ a b c, MeanAbs (joint ν I).toMeasure (fun p => ((observedTable T ν p).tripleRow (e j) (e k) a b c -
      (observedTable U ν (Trim.restrict e p)).tripleRow j k a b c) * Report.mark T η m p) K)
    (hs : ∀ a b c, MeanAbs (joint ν I).toMeasure (fun p => (W p).totalTriple j k a b c * Report.mark T η m p) E) :
    MeanAbs (joint ν I).toMeasure (edgeTerm ν T V H η m (e j) (e k)) (216 * C * (K + E)) := by
  let f (p : Sample I) (a b c : Chain.Label) :=
    edgeChain V H (T.pos (e j)) (T.pos (e k))
      (probe a) (probe b) (probe c) *
      (((observedTable T ν p).tripleRow (e j) (e k) a b c -
        (observedTable U ν (Trim.restrict e p)).tripleRow j k a b c) * Report.mark T η m p +
          (W p).totalTriple j k a b c * Report.mark T η m p)
  have h (a b c) : MeanAbs (joint ν I).toMeasure (fun p => f p a b c) (C * (K + E)) :=
    ((hp a b c).add (hs a b c)).mul (hc a b c)
  have hh := MeanAbs.sum (u := fun p a => ∑ b, ∑ c, f p a b c)
    (fun a => MeanAbs.sum (u := fun p b => ∑ c, f p a b c)
      (fun b => MeanAbs.sum (u := fun p c => f p a b c) (h a b)))
  rw [show 216 * C * (K + E) = Fintype.card Chain.Label *
    (Fintype.card Chain.Label * (Fintype.card Chain.Label * (C * (K + E)))) by norm_num [Chain.Label]; ring]
  refine hh.congr ?_
  intro p
  rw [edgeTerm, Probe.replace_triple _ (W p) (e j) (e k) j k hjk (edge_triple _ _ _ _)]
  simp only [Finset.sum_mul, f, mul_assoc, add_mul]


theorem edge_of_row (j k : I)
    (hc : ∀ a b c, |edgeChain V H (T.pos j) (T.pos k)
      (probe a) (probe b) (probe c)| ≤ C)
    (hp : ∀ a b c, MeanAbs (joint ν I).toMeasure
      (fun p => (observedTable T ν p).tripleRow j k a b c * Report.mark T η m p) E) :
    MeanAbs (joint ν I).toMeasure (edgeTerm ν T V H η m j k) (216 * C * E) := by
  let f (p : Sample I) (a b c : Chain.Label) :=
    edgeChain V H (T.pos j) (T.pos k)
      (probe a) (probe b) (probe c) *
        ((observedTable T ν p).tripleRow j k a b c * Report.mark T η m p)
  have h (a b c) : MeanAbs (joint ν I).toMeasure (fun p => f p a b c) (C * E) :=
    (hp a b c).mul (hc a b c)
  have hh := MeanAbs.sum (u := fun p a => ∑ b, ∑ c, f p a b c)
    (fun a => MeanAbs.sum (u := fun p b => ∑ c, f p a b c)
      (fun b => MeanAbs.sum (u := fun p c => f p a b c) (h a b)))
  rw [show 216 * C * E = Fintype.card Chain.Label *
    (Fintype.card Chain.Label * (Fintype.card Chain.Label * (C * E)))
    by norm_num [Chain.Label]; ring]
  refine hh.congr ?_
  intro p
  rw [edgeTerm, (observedTable T ν p).triple_defect j k (edge_triple _ _ _ _)]
  simp only [Finset.sum_mul, f, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid
end
