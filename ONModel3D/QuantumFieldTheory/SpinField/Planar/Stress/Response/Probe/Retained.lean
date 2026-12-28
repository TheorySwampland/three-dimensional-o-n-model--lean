module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Cost

/-! After centering the external product, collect the effects of the
long tuples and the two rigid derivatives. No approximation is made
to the two magnetic signals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior
open Chain (MeanAbs)
open Chain.Detector (joint)


variable {I : Type} [Fintype I] {ν : Grid.Law}
    {T : Grid.Table I} {h a B M E : ℝ} {u : Test} {x y : Point 2}

/-- The two errors of the total rigid derivative, before any estimate. -/
def rigidError (ν : Grid.Law) (U : Grid.Table I) (u : Test)
    (Y : I × Fin 2 → ℝ) : ℝ :=
  let D := Chain.Table.ofPosterior U.pos ν U.signal U.velocity Y
  D.pairError (motion u) + D.tripleError (motion u) (Flux.cutLine u.stream)

def rigidTest (ν : Grid.Law) (U : Grid.Table (I ⊕ Fin 2)) (u : Test)
    (c : ℝ) (p : Sample (I ⊕ Fin 2)) : ℝ :=
  rigidError ν U u (output U.signal p) * (product U p - c)

def retained (ν : Grid.Law) (U : Grid.Table (I ⊕ Fin 2)) (u : Test)
    (M c : ℝ) (p : Sample (I ⊕ Fin 2)) : ℝ :=
  kept ν U u M (output U.signal p) * (product U p - c)

theorem retained_bound (hT : FiniteMoment ν T) (z : Spacing → Spacing) (b : Spacing)
    (c m : ℝ) (d : Cell.Buffer u) (hM : M ≤ 1) (hd : M ≤ d.radius)
    (hx : x ∈ tsupport ⇑u.left) (hy : y ∈ tsupport ⇑u.right)
    (ht : Bounds ν h a B (extend T z b h c x y))
    (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B) (j : Selection (I ⊕ Fin 2))
    (hr : MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (rigidTest ν (extend T z b h c x y) u m) E) :
    let U := extend T z b h c x y
    Integrable (retained ν U u M m) (joint ν (I ⊕ Fin 2)).toMeasure ∧
      |c ^ 2 * variation ν z b u h x y -
        ∫ p, retained ν U u M m p ∂(joint ν (I ⊕ Fin 2)).toMeasure| ≤
      longPrice ν h a B U u m M j + E := by
  intro U
  obtain ⟨hi, he⟩ := score_centered hT z b h c m hx hy
  let F := fun p => scoreSum ν U u p * (product U p - m)
  have hg : MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => F p - retained ν U u M m p) (longPrice ν h a B U u m M j + E) := by
    refine ((long_defect ht hh ha hB u m M j).sub hr).congr ?_
    intro p
    unfold F retained rigidTest
    have hs : scoreSum ν U u p =
        kept ν U u M (output U.signal p) + discrepancy ν U u M (output U.signal p) :=
      score_eq ν T z b h c d hM hd hx hy p
    rw [hs]
    dsimp only [U, discrepancy, rigidError]
    ring
  have hk : Integrable (retained ν U u M m) (joint ν (I ⊕ Fin 2)).toMeasure :=
    (hi.sub hg.integrable).congr (.of_forall fun p => sub_sub_cancel _ _)
  refine ⟨hk, ?_⟩
  rw [← he, ← integral_sub hi hk]
  exact hg.estimate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
