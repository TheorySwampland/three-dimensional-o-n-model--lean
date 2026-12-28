module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Distance

/-! The two-window weight in a local posterior comparison. All estimates
refer to the same total variation distances as for an unmarked test.
Under the original measure the weighted price involves their fourth root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior
open Mesh.Root (Trim)
open Chain.Detector (joint)


variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table (I ⊕ Fin 2)} {U : Grid.Table J}
    {e : J ↪ I ⊕ Fin 2} {h a B M : ℝ} {n : ℕ}

/-- The price of testing two coupled mixed derivatives against the
centered product with the prescribed centering constant c. -/
def gapPrice (I J : Type) [Fintype I] [Fintype J] (a B c E : ℝ) : ℝ :=
  Real.sqrt (Trim.meanPrice I J a B E) *
    Real.sqrt (Real.sqrt (2 * (mixedPrice a B I + mixedPrice a B J)) *
      Real.sqrt (productPrice a B c I))

omit [Fintype I] [Fintype J] in
theorem normal_trim (he : Trim T U e M) (h : ℝ) :
    Trim (normal T h) (normal U h) e M := by
  refine ⟨he.root, he.pos, he.signal, ?_, he.covers⟩
  intro i d c
  exact congrArg (Chain.cost h d • ·) (he.velocity i d c)

def gap (ν : Grid.Law) (h : ℝ) (T : Grid.Table (I ⊕ Fin 2)) (U : Grid.Table J)
    (e : J ↪ I ⊕ Fin 2) (i : Fin n → J) (d : Fin n → Axis)
    (p : Sample (I ⊕ Fin 2)) : ℝ :=
  unitMixed ν T h (e ∘ i) d p - unitMixed ν U h i d (Trim.restrict e p)

theorem gap_abs (ht : Bounds ν h a B T) (he : Trim T U e M)
    (ha : 0 < a) (hB : 1 ≤ B) (i : Fin n → J) (d : Fin n → Axis) :
    (∫ p, |gap ν h T U e i d p| ∂(joint ν (I ⊕ Fin 2)).toMeasure) ≤
      Trim.meanPrice (I ⊕ Fin 2) J a B
        (Trim.variation (normal T h) (normal U h) e ν i d) := by
  have hu := ht.trim he
  exact Cluster.mean_gap ha hB ht.signal ht.velocity hu.signal hu.velocity
    (ρ := joint ν (I ⊕ Fin 2)) (MeasurePreserving.id _) (Trim.preserving_restrict ν e)
    (e ∘ i) i d d (.of_forall fun p k c => he.report p.1 p.2 (i k) c)

theorem gap_square (ht : Bounds ν h a B T) (he : Trim T U e M)
    (ha : 0 < a) (hB : 1 ≤ B) (i : Fin n → J) (d : Fin n → Axis) :
    Cluster.Square (joint ν (I ⊕ Fin 2)).toMeasure (gap ν h T U e i d)
      (2 * (mixedPrice a B (I ⊕ Fin 2) + mixedPrice a B J)) :=
  square_sub (ht.mixed_square ha hB (e ∘ i) d)
    (((ht.trim he).mixed_square ha hB i d).comap (Trim.preserving_restrict ν e))

theorem Bounds.product_two (ht : Bounds ν h a B T) (ha : 0 < a) (hB : 1 ≤ B) (c : ℝ) :
    MemLp (fun p => product T p - c) 2 (joint ν (I ⊕ Fin 2)).toMeasure := by
  have hy := measurable_output (fun j => (ht.signal j).measurable)
  have hm : Measurable (fun p => product T p - c) :=
    (((measurable_pi_apply (leftLabel I)).comp hy).mul
      ((measurable_pi_apply (rightLabel I)).comp hy)).sub measurable_const
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (ht.product_square ha hB c).mean_integrable

theorem gap_weighted (ht : Bounds ν h a B T) (he : Trim T U e M)
    (ha : 0 < a) (hB : 1 ≤ B) (i : Fin n → J) (d : Fin n → Axis) (c : ℝ) :
    let F := fun p => gap ν h T U e i d p * (product T p - c)
    Integrable F (joint ν (I ⊕ Fin 2)).toMeasure ∧
      (∫ p, |F p| ∂(joint ν (I ⊕ Fin 2)).toMeasure) ≤
      gapPrice (I ⊕ Fin 2) J a B c (Trim.variation (normal T h) (normal U h) e ν i d) := by
  have hf := gap_square ht he ha hB i d
  have hi := (memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable).mpr hf.integrable
  exact ⟨hi.integrable_mul (ht.product_two ha hB c),
    weighted_abs hf (ht.product_square ha hB c) (gap_abs ht he ha hB i d)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
