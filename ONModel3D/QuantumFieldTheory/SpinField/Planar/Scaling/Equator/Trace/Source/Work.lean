module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Correlation

/-! Work of the discrete divergence against the two motions. The
one-step enlargement keeps every boundary contribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source

open Critical Difference QFTInfra.Foundation
open Collision (State)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

def trim (B : Finset Site) (G : Tensor) : Tensor :=
  fun i j => restrict B (G i j)

theorem work (B : Finset Site) (G : Tensor) (a : Spacing) (v : Point 2 → Point 2) :
    pair (thicken B) (flux (trim B G)) (sampled a v) =
      -(2 * a.val) * ∑ x ∈ B, ∑ i, ∑ j,
        G i j x * Motion.slope v a.val (latticePoint a.val x) i j := by
  have he (i j : Fin 3) :
      ∑ x ∈ thicken B, sampled a v j x * delta i (restrict B (G i j)) x =
        -(2 * a.val) * ∑ x ∈ B, G i j x *
          Motion.slope v a.val (latticePoint a.val x) i j := by
    simp_rw [mul_comm (sampled a v j _)]
    rw [adjoint, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [sampled_delta]; ring
  rw [pair, Finset.sum_comm]
  simp only [flux, divergence, trim, Finset.mul_sum]
  have hr : (∑ x ∈ B, ∑ i, ∑ j, -(2 * a.val) *
      (G i j x * Motion.slope v a.val (latticePoint a.val x) i j)) =
      ∑ j, ∑ x ∈ B, ∑ i, -(2 * a.val) *
        (G i j x * Motion.slope v a.val (latticePoint a.val x) i j) := by
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hr]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simpa only [Finset.mul_sum] using he i j

variable (ν : State) (z : Spacing → Spacing) (a : Spacing) (w : Word)
    (T : Sensor) {S : LatticeFamily}

theorem work_shear (hS : IsRawField S) :
    pair (thicken T.sites) (flux (trim T.sites (correlation ν S z a w T)))
      (sampled a w.move.shear) = 2 * a.val * (3 * T.diagonal ν S z a w) := by
  rw [work, diagonal ν z a w T hS]
  have h (x : Site) := w.move.contraction a.property.ne' (latticePoint a.val x)
    (symmetric ν S z a w T x) (traceless ν z a w T hS x)
  simp only [h, mul_assoc, ← Finset.mul_sum]
  ring

theorem work_axial (hS : IsRawField S) :
    pair (thicken T.sites) (flux (trim T.sites (correlation ν S z a w T)))
      (sampled a w.move.axial) = -(2 * a.val) * (3 * T.diagonal ν S z a w) := by
  rw [work, diagonal ν z a w T hS]
  refine congrArg (-(2 * a.val) * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [slope_axial a.property.ne', Fin.sum_univ_three]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source
end
