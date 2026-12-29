module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Reflection
import Mathlib.Tactic.Ring

/-! Orthogonal transport of a two-tensor transports its contracted
derivative as a vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Matrix QFTInfra.Foundation
open scoped Topology

abbrev TwoTensor := Fin 3 → Fin 3 → Point 2 → ℝ

def contraction (T : TwoTensor) (x : Point 2) : Point 2 :=
  fun j => ∑ i, fderiv ℝ (T i j) x (Rotation.axis i)

theorem contraction_transport {R : Matrix (Fin 3) (Fin 3) ℝ}
    {T T' : TwoTensor} {x y : Point 2} (hR : R.transpose * R = 1)
    (hT : ∀ i j, DifferentiableAt ℝ (T i j) x)
    (he : ∀ i j, ∀ᶠ z in 𝓝 y,
      T' i j z = ∑ a, ∑ b, R i a * R j b * T a b (R.transpose.mulVec (z-y)+x)) :
    contraction T' y = R.mulVec (contraction T x) := by
  let L : Point 2 →L[ℝ] Point 2 := R.transpose.mulVecLin.toContinuousLinearMap
  let φ (z : Point 2) := L (z-y) + x
  let D (a b : Fin 3) := fderiv ℝ (T a b) x
  have hφ : HasFDerivAt φ L y := by
    have hd := (L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y)).add_const x
    simpa only [ContinuousLinearMap.comp_id, Function.comp_apply, id_eq, φ] using hd
  have hφy : φ y = x := by simp [φ]
  have hd (a b : Fin 3) : HasFDerivAt (T a b ∘ φ) ((D a b).comp L) y := by
    have hh : HasFDerivAt (T a b) (D a b) (φ y) := by
      rw [hφy]
      exact (hT a b).hasFDerivAt
    exact hh.comp y hφ
  have hcomp (i j : Fin 3) : fderiv ℝ (T' i j) y (Rotation.axis i) =
      ∑ a, ∑ b, R i a * R j b * D a b (L (Rotation.axis i)) := by
    have hh := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun b _ => (hd a b).const_mul (R i a * R j b)
    have hnear : T' i j =ᶠ[𝓝 y] (fun z => ∑ a, ∑ b, R i a * R j b * T a b (φ z)) :=
      he i j
    rw [(hh.congr_of_eventuallyEq hnear).fderiv]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  have hcol (a : Fin 3) : ∑ i, R i a • Rotation.axis i = R.mulVec (Rotation.axis a) := by
    calc
      _ = ∑ i, (Pi.single i (R i a) : Point 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Rotation.axis, ← Pi.single_smul, smul_eq_mul, mul_one]
      _ = R.col a := LinearMap.sum_single_apply (fun _ : Fin 3 => ℝ) (R.col a)
      _ = _ := (Matrix.mulVec_single_one R a).symm
  have haxis (a : Fin 3) : ∑ i, R i a • L (Rotation.axis i) = Rotation.axis a := by
    calc
      _ = L (∑ i, R i a • Rotation.axis i) := by simp only [map_sum, map_smul]
      _ = _ := by
        rw [hcol]
        change R.transpose.mulVec (R.mulVec (Rotation.axis a)) = Rotation.axis a
        rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  have hcontract (a b : Fin 3) : ∑ i, R i a * D a b (L (Rotation.axis i)) =
      D a b (Rotation.axis a) := by
    rw [← haxis a, map_sum]
    simp only [map_smul, smul_eq_mul]
  funext j
  rw [Matrix.mulVec_apply_eq_sum]
  change (∑ i, fderiv ℝ (T' i j) y (Rotation.axis i)) = ∑ b, R j b * ∑ a, D a b (Rotation.axis a)
  simp only [hcomp]
  calc
    (∑ i, ∑ a, ∑ b, R i a * R j b * D a b (L (Rotation.axis i))) =
        ∑ a, ∑ b, ∑ i, R i a * R j b * D a b (L (Rotation.axis i)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ a, ∑ b, R j b * D a b (Rotation.axis a) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← hcontract a b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
