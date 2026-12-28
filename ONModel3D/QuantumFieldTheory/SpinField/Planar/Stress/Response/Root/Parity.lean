module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedFlip

/-! At a physical cell center, simultaneous inversion of the offset,
orientation and spin sites reverses the quadratic correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology ContDiff
open Grid (Marks)


variable {ν : Grid.Law}

theorem displacement_flip (H : Marks) (n : ℕ) :
    ∀ᵐ t ∂(Grid.Net.law H).toMeasure, displacement H n (Grid.Net.flip H t) =
      -displacement H n t := by
  filter_upwards [Grid.Cube.offset_ae (Equiv.refl _) (fun _ => false) H] with t ht
  rw [displacement, Grid.Net.flip, ht, Grid.Net.frame_neg, smul_neg]
  rfl

theorem correction_mirror (W : Grid.Window) (ν : Grid.Law) (H : Marks)
    (k n : ℕ) (h M : ℝ) (o : Point 2) {v : Point 2 → Point 2} (hv : ContDiff ℝ ∞ v) :
    let P := Grid.Net.plan W ν H k (n*h) M
    let V := residualWeights P (displacement H n) h o (Flux.quadratic v o)
    ∀ᵐ t ∂(Grid.Net.law H).toMeasure, Transforms
      (Grid.Net.table W ν H k (n*h) M (Grid.Net.flip H t)) M
      (Equiv.refl _) Posterior.parity (-1) (V (Grid.Net.flip H t)) (V t) := by
  dsimp only
  filter_upwards [displacement_flip H n] with t ht
  intro m _ _ i _ b
  let T := Grid.Net.table W ν H k (n*h) M
  let x := points (T (Grid.Net.flip H t)) h o (displacement H n (Grid.Net.flip H t)) m i
  have hx : points (T t) h o (displacement H n t) m i = Flux.mirror o ∘ x := by
    funext j
    dsimp only [Function.comp_apply, x, points, T, Flux.mirror]
    rw [ht, Grid.Net.flip_pos, smul_neg, two_smul]
    abel
  change h⁻¹ ^ Chain.steps b * Flux.term (Flux.quadratic v o) m
      (points (T t) h o (displacement H n t) m i) b = -1 *
    ((∏ j, Flux.parity (b j)) *
      (h⁻¹ ^ Chain.steps b * Flux.term (Flux.quadratic v o) m x b))
  rw [hx, Flux.quadratic_odd hv o m x b]
  ring

theorem residual_odd (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (H : Marks)
    (k n : ℕ) (h M : ℝ) (o : Point 2) {v : Point 2 → Point 2} (hv : ContDiff ℝ ∞ v) :
    let X := residual ν W H k n h M o (Flux.quadratic v o)
    ∀ σ, X (σ ∘ Neg.neg) = -X σ := by
  let P := Grid.Net.plan W ν H k (n*h) M
  let V := residualWeights P (displacement H n) h o (Flux.quadratic v o)
  let X := raw ν (n*h) M ((k:ℝ)^3) P.law P.data V
  intro X' σ
  have he : X (σ ∘ Neg.neg) = -1 * X σ :=
    raw_reflect (V := V) hν W H k (n*h) M ((k:ℝ)^3)
      (correction_mirror W ν H k n h M o hv) σ
  change (n:ℝ)^3 * X (σ ∘ Neg.neg) = -((n:ℝ)^3 * X σ)
  rw [he, neg_one_mul, mul_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
