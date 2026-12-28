module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Report

/-! Cost of replacing one rooted tuple by its local posterior when
the two additional marked readings remain in the test. Translation
costs are converted at the same scale on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior
open Mesh.Root (Trim)
open Chain (MeanAbs)
open Chain.Detector (joint)
open scoped Classical


variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table (I ⊕ Fin 2)} {U : Grid.Table J}
    {e : J ↪ I ⊕ Fin 2} {h a B M : ℝ} {n : ℕ}

def physicalWeight (T : Grid.Table J) (u : Test) (h : ℝ)
    (i : Fin n → J) (d : Fin n → Axis) : ℝ :=
  h⁻¹ ^ Chain.steps d * Flux.coefficient u.stream n (T.pos ∘ i) d

def tuple (ν : Grid.Law) (T : Grid.Table J) (u : Test) (i : Fin n → J)
    (p : Sample J) : ℝ :=
  Chain.atTuple T.pos ν T.signal T.velocity (output T.signal p)
    (motion u) (Flux.boundary u.stream) n i

theorem tuple_eq (ν : Grid.Law) (T : Grid.Table J) (u : Test)
    (hh : 0 < h) (i : Fin n → J) (p : Sample J) :
    tuple ν T u i p = ∑ d, physicalWeight T u h i d * unitMixed ν T h i d p := by
  unfold tuple Chain.atTuple
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [normal_eq, physicalWeight, mul_mul_mul_comm, inv_pow, inv_mul_cancel₀
    (pow_ne_zero _ hh.ne'), one_mul]
  rfl

def shortPrice (ν : Grid.Law) (h a B : ℝ) (T : Grid.Table (I ⊕ Fin 2))
    (U : Grid.Table J) (e : J ↪ I ⊕ Fin 2) (u : Test) (c : ℝ) (i : Fin n → J) : ℝ :=
  ∑ d, |physicalWeight U u h i d| *
    gapPrice (I ⊕ Fin 2) J a B c (Trim.variation (normal T h) (normal U h) e ν i d)

theorem short_tuple (ht : Bounds ν h a B T) (he : Trim T U e M)
    (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B) (u : Test) (c : ℝ) (i : Fin n → J) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (tuple ν T u (e ∘ i) p - tuple ν U u i (Trim.restrict e p)) *
        (product T p - c))
      (shortPrice ν h a B T U e u c i) := by
  have hd (d : Fin n → Axis) : physicalWeight T u h (e ∘ i) d = physicalWeight U u h i d := by
    have hp : T.pos ∘ (e ∘ i) = U.pos ∘ i := funext fun j => (he.pos (i j)).symm
    rw [physicalWeight, physicalWeight, hp]
  have hg (d : Fin n → Axis) : MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => gap ν h T U e i d p * (product T p - c))
      (gapPrice (I ⊕ Fin 2) J a B c (Trim.variation (normal T h) (normal U h) e ν i d)) := by
    obtain ⟨hi, hb⟩ := gap_weighted ht he ha hB i d c
    exact ⟨hi, hb⟩
  refine MeanAbs.congr (F := fun p => ∑ d, physicalWeight U u h i d *
    (gap ν h T U e i d p * (product T p - c))) ?_ ?_
  · exact MeanAbs.sum_price (fun d _ => (hg d).mul (c := physicalWeight U u h i d) le_rfl)
  intro p
  simp only [tuple_eq ν _ _ hh, hd, ← Finset.sum_sub_distrib, Finset.sum_mul,
    ← mul_sub, mul_assoc, gap]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
