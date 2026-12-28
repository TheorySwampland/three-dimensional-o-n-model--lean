module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Score

/-! Center the test of the score without changing its response. Each
ordinary or marked report has mean-zero logarithmic derivative because
the posterior uses the actual prior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior
open Chain.Detector (joint)


variable {I : Type} [Fintype I] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {x y : Point 2} {u : Test}

abbrev Sample (I : Type) := SpinConfiguration 2 × (I × Fin 2 → ℝ)

def scoreSum (ν : ProbabilityMeasure (SpinConfiguration 2))
    (T : Grid.Table I) (u : Test) (p : Sample I) : ℝ :=
  (Chain.Table.ofPosterior T.pos ν T.signal T.velocity (output T.signal p)).positionSum
    (motion u)

theorem score_zero {T : Grid.Table I} (hT : FiniteMoment ν T) (u : Test) :
    Integrable (scoreSum ν T u) (joint ν I).toMeasure ∧
      (∫ p, scoreSum ν T u p ∂(joint ν I).toMeasure) = 0 := by
  let d := fun i b => Chain.value (Chain.globalProbe (T.pos i) b) (motion u (T.pos i))
  let F (i : I) (b : Posterior.Axis) (p : Sample I) :=
    d i b * sampledScore ν T.signal T.velocity i b p
  have hs (i b) := sampledScore_zero (fun j => (hT.signal j).measurable)
    (fun k a j => (hT.velocity k a j).measurable)
    (fun j => (hT.velocity i b j).integrable)
  have hi (i b) : Integrable (F i b) (joint ν I).toMeasure := (hs i b).1.const_mul _
  have hz (i b) : (∫ p, F i b p ∂(joint ν I).toMeasure) = 0 := by
    unfold F
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ (hs i b).2
  have hj (i : I) : Integrable (fun p => ∑ b, F i b p) (joint ν I).toMeasure :=
    integrable_finsetSum _ fun b _ => hi i b
  change Integrable (fun p => ∑ i, ∑ b, F i b p) (joint ν I).toMeasure ∧
    (∫ p, ∑ i, ∑ b, F i b p ∂(joint ν I).toMeasure) = 0
  refine ⟨integrable_finsetSum _ fun i _ => hj i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => hj i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ (fun b _ => hi i b)]
  exact Finset.sum_eq_zero fun b _ => hz i b

def product (T : Grid.Table (I ⊕ Fin 2)) (p : Sample (I ⊕ Fin 2)) : ℝ :=
  output T.signal p (leftLabel I) * output T.signal p (rightLabel I)

theorem score_centered {T : Grid.Table I} (hT : FiniteMoment ν T)
    (z : Spacing → Spacing) (b : Spacing) (h c a : ℝ)
    (hx : x ∈ tsupport ⇑u.left) (hy : y ∈ tsupport ⇑u.right) :
    let U := extend T z b h c x y
    let F := fun p => scoreSum ν U u p * (product U p - a)
    Integrable F (joint ν (I ⊕ Fin 2)).toMeasure ∧
      (∫ p, F p ∂(joint ν (I ⊕ Fin 2)).toMeasure) =
        c ^ 2 * variation ν z b u h x y := by
  intro U F
  obtain ⟨hm, he⟩ := marked_integral hT z b h c hx hy
  obtain ⟨hi, hz⟩ := score_zero (hT.extend z b h c x y) u
  have hf : F = fun p => marked ν U u p - scoreSum ν U u p * a := by
    funext p
    unfold F
    rw [mul_sub]
    rfl
  rw [hf]
  refine ⟨hm.sub (hi.mul_const a), ?_⟩
  rw [integral_sub hm (hi.mul_const a), he, integral_mul_const, hz, zero_mul, sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
