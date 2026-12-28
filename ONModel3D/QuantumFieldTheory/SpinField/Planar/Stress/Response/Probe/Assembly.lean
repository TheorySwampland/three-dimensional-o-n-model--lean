module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Crop

/-! Exact finite-design Ward identity. The retained sum has only ordinary
roots. The long tuples and the two total rigid derivatives appear as
an explicit discrepancy, before any approximation of a posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh
open Chain.Detector (joint)


variable {I : Type} [Fintype I] {ν : Grid.Law}
    {u : Test} {M : ℝ} {x y : Point 2}

def kept (ν : Grid.Law) (T : Grid.Table (I ⊕ Fin 2)) (u : Test) (M : ℝ)
    (Y : (I ⊕ Fin 2) × Fin 2 → ℝ) : ℝ :=
  ∑ j : I,
    (Chain.rooted {T with root := .inl j} ν Y M (motion u) (Flux.boundary u.stream) 2 +
      Chain.rooted {T with root := .inl j} ν Y M (motion u) (Flux.boundary u.stream) 3)

def discrepancy (ν : Grid.Law) (T : Grid.Table I) (u : Test) (M : ℝ)
    (Y : I × Fin 2 → ℝ) : ℝ :=
  let D := Chain.Table.ofPosterior T.pos ν T.signal T.velocity Y
  Chain.defect T ν Y M (motion u) (Flux.boundary u.stream) -
    D.pairError (motion u) - D.tripleError (motion u) (Flux.cutLine u.stream)

theorem score_eq (ν : Grid.Law) (T : Grid.Table I)
    (z : Spacing → Spacing) (b : Spacing) (h c : ℝ)
    (d : Cell.Buffer u) (hM : M ≤ 1) (hd : M ≤ d.radius)
    (hx : x ∈ tsupport ⇑u.left) (hy : y ∈ tsupport ⇑u.right)
    (p : Sample (I ⊕ Fin 2)) :
    let U := extend T z b h c x y
    let Y := Posterior.output U.signal p
    scoreSum ν U u p = kept ν U u M Y + discrepancy ν U u M Y := by
  intro U Y
  let D := Chain.Table.ofPosterior U.pos ν U.signal U.velocity Y
  have he := Chain.root_pair_triple U ν Y M (motion u) (Flux.boundary_closed u.stream)
  dsimp only at he
  rw [Fintype.sum_sum_type] at he
  have hm (j : Fin 2) (m : ℕ) :
      Chain.rooted {U with root := .inr j} ν Y M (motion u) (Flux.boundary u.stream) m = 0 :=
    rooted_mark ν T z b h c d hM hd hx hy Y j m
  simp only [hm, Finset.sum_const_zero, add_zero] at he
  have ha : kept ν U u M Y + Chain.defect U ν Y M (motion u) (Flux.boundary u.stream) =
      D.positionSum (motion u) + D.pairError (motion u) +
      D.tripleError (motion u) (Flux.cutLine u.stream) :=
    he.trans (D.assembly _ _)
  change D.positionSum (motion u) = kept ν U u M Y +
    (Chain.defect U ν Y M (motion u) (Flux.boundary u.stream) -
      D.pairError (motion u) - D.tripleError (motion u) (Flux.cutLine u.stream))
  linear_combination -ha

theorem integrated_chain {T : Grid.Table I} (hT : FiniteMoment ν T)
    (z : Spacing → Spacing) (b : Spacing) (h c a : ℝ)
    (d : Cell.Buffer u) (hM : M ≤ 1) (hd : M ≤ d.radius)
    (hx : x ∈ tsupport ⇑u.left) (hy : y ∈ tsupport ⇑u.right) :
    let U := extend T z b h c x y
    let F (p : Sample (I ⊕ Fin 2)) :=
      let Y := Posterior.output U.signal p
      (kept ν U u M Y + discrepancy ν U u M Y) * (product U p - a)
    Integrable F (joint ν (I ⊕ Fin 2)).toMeasure ∧
      (∫ p, F p ∂(joint ν (I ⊕ Fin 2)).toMeasure) =
        c ^ 2 * variation ν z b u h x y := by
  intro U F
  have hf : F = fun p => scoreSum ν U u p * (product U p - a) := by
    funext p
    exact congrArg (· * (product U p - a)) (score_eq ν T z b h c d hM hd hx hy p).symm
  rw [hf]
  exact score_centered hT z b h c a hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
