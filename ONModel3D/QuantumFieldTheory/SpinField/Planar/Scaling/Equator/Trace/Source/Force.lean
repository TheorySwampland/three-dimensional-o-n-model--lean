module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Moment
import Mathlib.Tactic.Ring

/-! A vector of magnetic sources supported in one enlargement of
the sampling window. The centered divergence carries the Jacobian
and one common contact coefficient for all labels and all orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source

open Critical Difference QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable (a : Spacing) (w : Word) (W : Fin w.n → Site → ℝ)
    (B : Finset Site) (c : ℝ)

def density (x : Site) :=
  ∑ i, W i x * w.test i (latticePoint a.val x)

def gradient (j : Fin 3) (x : Site) :=
  ∑ i, W i x * fderiv ℝ (w.test i) (latticePoint a.val x) (Pi.single j 1)

def force (j : Fin 3) (x : Site) :=
  delta j (restrict B (fun y => (1 + c / 3) * density a w W y)) x -
    2 * a.val * restrict B (gradient a w W j) x

theorem gradient_pair (v : Point 2 → Point 2) (x : Site) :
    ∑ j, gradient a w W j x * sampled a v j x =
      ∑ i, W i x * fderiv ℝ (w.test i) (latticePoint a.val x) (v (latticePoint a.val x)) := by
  let p := v (latticePoint a.val x)
  have he : ∑ j, p j • (Pi.single j 1 : Point 2) = p := by
    simp_rw [← Pi.single_smul, smul_eq_mul, mul_one]
    exact Finset.univ_sum_single p
  simp only [gradient, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [show v (latticePoint a.val x) = ∑ j, p j • (Pi.single j 1 : Point 2)
    from he.symm, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [map_smul, smul_eq_mul, sampled, p]
    ring

theorem force_pair (v : Point 2 → Point 2) :
    pair (thicken B) (force a w W B c) (sampled a v) =
      ∑ x ∈ B, (-(1 + c / 3) * density a w W x * divergence (sampled a v) x -
        2 * a.val * ∑ i, W i x *
          fderiv ℝ (w.test i) (latticePoint a.val x) (v (latticePoint a.val x))) := by
  have he (j : Fin 3) :
      ∑ x ∈ thicken B, sampled a v j x * force a w W B c j x =
        ∑ x ∈ B, (-(1 + c / 3) * density a w W x * delta j (sampled a v j) x -
          2 * a.val * (gradient a w W j x * sampled a v j x)) := by
    simp only [force, mul_comm (sampled a v j _), sub_mul, Finset.sum_sub_distrib,
      adjoint, mul_assoc (2 * a.val), ← Finset.mul_sum, restrict_sum]
    simp only [neg_mul, Finset.sum_neg_distrib]
  rw [pair, Finset.sum_comm]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, gradient_pair]
  rfl

theorem force_shear :
    pair (thicken B) (force a w W B c) (sampled a w.move.shear) =
      2 * a.val * ∑ x ∈ B, ∑ i,
        W i x * w.move.slide (w.test i) (latticePoint a.val x) := by
  rw [force_pair]
  simp only [divergence_shear, mul_zero, zero_sub, Motion.slide_apply, mul_neg,
    Finset.sum_neg_distrib, ← Finset.mul_sum]

theorem force_axial :
    pair (thicken B) (force a w W B c) (sampled a w.move.axial) =
      2 * a.val * ((∑ x ∈ B, ∑ i, W i x * w.move.stretch (w.test i) (latticePoint a.val x)) -
        c * ∑ x ∈ B, ∑ i, W i x * w.move.mark (w.test i) (latticePoint a.val x)) := by
  rw [force_pair]
  simp only [divergence_axial, density, Motion.stretch_apply, Motion.mark_apply,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source
end
