module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Posterior.Signal

/-! The quadratic term reverses sign under inversion on each thermal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor

open Critical Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology ContDiff
open Response.Root (Weight Transforms raw centered_transform residual residualWeights
  displacement correction_mirror)
open Response

variable {β : ℝ} {ν : Grid.Law}

theorem raw_reflect (hν : Detect.Row β ν)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (ℓ M K : ℝ)
    {V : Grid.Net.Public H → Weight (Grid.Net.Index k M)} {d : ℝ}
    (hw : ∀ᵐ t ∂(Grid.Net.law H).toMeasure, Transforms
      (Grid.Net.table W ν H k ℓ M (Grid.Net.flip H t)) M (Equiv.refl _) Posterior.parity
        d (V (Grid.Net.flip H t)) (V t)) (σ : SpinConfiguration 2) :
    raw ν ℓ M K (Grid.Net.law H) (Grid.Net.table W ν H k ℓ M) V (σ ∘ Neg.neg) =
      d * raw ν ℓ M K (Grid.Net.law H) (Grid.Net.table W ν H k ℓ M) V σ := by
  rw [raw, raw, mul_left_comm d, ← integral_const_mul d]
  congr 1
  conv_rhs => rw [← (Grid.Net.flip_preserving H).integral_comp']
  apply integral_congr_ae
  filter_upwards [hw, Grid.Net.flip_matches W ν H k ℓ M] with t ht h'
  exact centered_transform h' (Detect.Posterior.reflect_preserving hν) ht σ

theorem residual_odd (hν : Detect.Row β ν) (W : Grid.Window) (H : Grid.Marks)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor
end
