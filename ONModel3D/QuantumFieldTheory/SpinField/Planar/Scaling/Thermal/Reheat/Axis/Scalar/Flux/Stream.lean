module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Tilt.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Killing.Equation

/-! An elementary stream field turns the physical tensor pairing
into the two-coordinate second-order curl test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical QFTInfra.Foundation
open Stress.WardFlux.Single (Killing)
open scoped ContDiff

def stream (i j : Fin 3) (g : Point 2 → ℝ) (k : Fin 3) (x : Point 2) : ℝ :=
  Killing.delta j k * Killing.along i g x - Killing.delta i k * Killing.along j g x

theorem stream_smooth (i j : Fin 3) {g : Point 2 → ℝ} (hg : ContDiff ℝ ∞ g) (k : Fin 3) :
    ContDiff ℝ ∞ (stream i j g k) :=
  (contDiff_const.mul (Killing.smooth_along hg i)).sub
    (contDiff_const.mul (Killing.smooth_along hg j))

theorem stream_support (i j : Fin 3) (g : Point 2 → ℝ) (k : Fin 3) :
    tsupport (stream i j g k) ⊆ tsupport g := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hnot
  have hz (l : Fin 3) : Killing.along l g x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm =>
      hnot (tsupport_fderiv_apply_subset ℝ (Rotation.axis l) hm))
  exact (Function.mem_support.mp hx) (by simp [stream, hz])

theorem stream_compact (i j : Fin 3) {g : Point 2 → ℝ} (hg : HasCompactSupport g) (k : Fin 3) :
    HasCompactSupport (stream i j g k) :=
  hg.of_isClosed_subset (isClosed_tsupport _) (stream_support i j g k)

private theorem stream_along {g : Point 2 → ℝ} (hg : ContDiff ℝ ∞ g)
    (i j k l : Fin 3) (x : Point 2) :
    Killing.along k (stream i j g l) x =
      Killing.delta j l * Killing.along k (Killing.along i g) x -
        Killing.delta i l * Killing.along k (Killing.along j g) x := by
  unfold stream
  rw [Killing.along_sub (contDiff_const.mul (Killing.smooth_along hg i))
    (contDiff_const.mul (Killing.smooth_along hg j)),
    Killing.along_mul (Killing.smooth_along hg i), Killing.along_mul (Killing.smooth_along hg j)]

theorem stream_divergence (i j : Fin 3) {g : Point 2 → ℝ} (hg : ContDiff ℝ ∞ g) (x : Point 2) :
    (∑ k, fderiv ℝ (stream i j g k) x (Rotation.axis k)) = 0 := by
  change (∑ k, Killing.along k (stream i j g k) x) = 0
  simp only [stream_along hg, Finset.sum_sub_distrib, Killing.delta, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact sub_eq_zero.mpr (Killing.along_comm hg j i x)

theorem stream_pairing (i j : Fin 3) {g : Point 2 → ℝ} (hg : ContDiff ℝ ∞ g)
    (T : TwoTensor) (x : Point 2) :
    (∑ k, ∑ l, T k l x * fderiv ℝ (stream i j g l) x (Rotation.axis k)) =
      ∑ k, (T k j x * fderiv ℝ (fun z => fderiv ℝ g z (Rotation.axis i)) x (Rotation.axis k) -
        T k i x * fderiv ℝ (fun z => fderiv ℝ g z (Rotation.axis j)) x (Rotation.axis k)) := by
  change (∑ k, ∑ l, T k l x * Killing.along k (stream i j g l) x) =
    ∑ k, (T k j x * Killing.along k (Killing.along i g) x -
      T k i x * Killing.along k (Killing.along j g) x)
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [stream_along hg, mul_sub, Killing.delta, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
