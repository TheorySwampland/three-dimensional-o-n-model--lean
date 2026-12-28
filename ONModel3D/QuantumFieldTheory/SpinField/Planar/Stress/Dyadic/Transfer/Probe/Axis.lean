module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Speed

/-! A direct long-edge estimate and bounds for the changes of basis
in the mixed derivatives. Both ordinary probes and their Lie brackets
have at most linear growth in the physical coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Mesh Mesh.Chain Posterior
open Mesh.Root (Trim)
open Mesh.Chain.Detector (joint)

open Matrix

variable {x : Point 2} {R : ℝ}

private theorem value_le (hx : ‖x‖ ≤ R) (d : Chain.Label)
    {X : Motion} (ht : ‖X.1‖ ≤ 4) (hw : ‖X.2‖ ≤ 2) :
    |value (globalProbe x d) X| ≤ 8 * (1 + R) := by
  have hr := (norm_nonneg _).trans hx
  rw [Variation.local_value]
  by_cases hd : d.1 = 0
  · simp only [value, Variation.locate, Chain.probe, hd, ↓reduceIte, dotProduct_zero, add_zero,
      dotProduct_single, mul_one]
    refine (coord _ _).trans ?_
    rw [Chain.velocity]
    refine (norm_add_le _ _).trans ((add_le_add ht (cross_bound _ _)).trans ?_)
    nlinarith only [mul_le_mul hx hw (norm_nonneg _) hr, hr]
  simp only [value, Variation.locate, Chain.probe, hd, ↓reduceIte, dotProduct_zero, zero_add,
    dotProduct_single, mul_one]
  exact (coord _ _).trans (hw.trans (by linarith))

theorem value_probe (hx : ‖x‖ ≤ R) (d a : Chain.Label) :
    |value (globalProbe x d) (probe a)| ≤ 8 * (1 + R) :=
  value_le hx d ((probe_bound a).1.trans (by norm_num)) ((probe_bound a).2.trans (by norm_num))

private theorem cross_le {u v : Point 2} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖u ⨯₃ v‖ ≤ 2 := by
  refine (cross_bound u v).trans ?_
  nlinarith only [mul_le_mul hu hv (norm_nonneg _) zero_le_one]

theorem value_bracket (hx : ‖x‖ ≤ R) (d a b : Chain.Label) :
    |value (globalProbe x d) (bracket (probe a) (probe b))| ≤ 8 * (1 + R) := by
  obtain ⟨ha, ha'⟩ := probe_bound a
  obtain ⟨hb, hb'⟩ := probe_bound b
  apply value_le hx d
  · exact (norm_sub_le _ _).trans ((add_le_add (cross_le ha' hb) (cross_le hb' ha)).trans_eq
      (by norm_num))
  exact cross_le ha' hb'

variable {I : Type} [Fintype I] {ν : Grid.Law} {T : Grid.Table (I ⊕ Fin 2)}
    {u : Test} {m C E : ℝ}

theorem edge_of_row (j k : I ⊕ Fin 2)
    (hc : ∀ a b c, |edgeChain (motion u) (Flux.cutLine u.stream) (T.pos j) (T.pos k)
      (probe a) (probe b) (probe c)| ≤ C)
    (hp : ∀ a b c, MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (observedTable T ν p).tripleRow j k a b c * (product T p - m)) E) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (edgeTerm ν T u m j k) (216 * C * E) := by
  let f (p : Sample (I ⊕ Fin 2)) (a b c : Chain.Label) :=
    edgeChain (motion u) (Flux.cutLine u.stream) (T.pos j) (T.pos k)
      (probe a) (probe b) (probe c) *
        ((observedTable T ν p).tripleRow j k a b c * (product T p - m))
  have h (a b c) : MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (fun p => f p a b c) (C * E) :=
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
