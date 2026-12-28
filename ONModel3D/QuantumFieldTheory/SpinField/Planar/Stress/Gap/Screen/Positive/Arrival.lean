module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Scale

/-! Compare the transverse magnetization with the response to the rotated field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open StatisticalMechanics.Stiffness
open scoped InnerProductSpace

variable {V E : Type} [Fintype V] [Fintype E]

open Predict (openKernel)

def arrival (x y : E → V) (J : E → ℝ) (a b : V → ℝ) (i : V) :=
  ∑ j, b j * Slab.kernel (N := 2) 0 1 x y J (a+b) i j

variable (x y : E → V) {J : E → ℝ} {a b : V → ℝ}

theorem arrival_nonneg (hJ : 0 ≤ J) (a : V → ℝ) (hb : 0 ≤ b) (i : V) :
    0 ≤ arrival x y J a b i :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (hb j) (Slab.kernel_nonneg (by decide) hJ _ _)

theorem arrival_lower (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) (i : V) :
    arrival x y J a b i ≤ M x y J a b 1 i := by
  classical
  rw [M_vertical]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hb j)
  simpa [horizontal, vertical] using kernel_lower x y (Real.pi / 2) hJ ha hb i j

theorem M_nonneg (hJ : 0 ≤ J) (a : V → ℝ) (hb : 0 ≤ b) (i : V) :
    0 ≤ M x y J a b 1 i := by
  classical
  rw [M_vertical]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hb j)
    (Predict.openKernel_nonneg (matrix_nonneg x y hJ) _ _)

theorem M_upper (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) {t C : ℝ}
    (hc : Z x y J (a+b) 0 ≤ C * turnZ x y J a b t) (i : V) :
    M x y J (horizontal a b t) (vertical b t) 1 i ≤ C * arrival x y J a b i := by
  classical
  rw [M_vertical, arrival, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hp := kernel_upper x y t hJ ha hb i j
  have hk := Slab.kernel_nonneg (N := 2) (i := 0) (j := 1) (u := x) (v := y) (h := a+b)
    (by decide) hJ i j
  have he : openKernel (matrix x y J) (field (horizontal a b t) (vertical b t)) i j ≤
      C * Slab.kernel (N := 2) 0 1 x y J (a+b) i j := by
    refine le_of_mul_le_mul_right (hp.trans ?_) (turnZ_pos x y J a b t)
    exact (mul_le_mul_of_nonneg_left hc hk).trans_eq (by ring)
  rw [mul_left_comm C]
  exact mul_le_mul (mul_le_of_le_one_left (hb j) (Real.sin_le_one t)) he
    (Predict.openKernel_nonneg (matrix_nonneg x y hJ) _ _) (hb j)

theorem arrival_upper (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) (i : V) :
    M x y J a b 1 i ≤ Real.exp (2 * Angle.cross x y J a b) * arrival x y J a b i := by
  have h := Z_le x y hJ ha hb
  rw [← turnZ_half x y J a b] at h
  simpa [horizontal, vertical] using M_upper x y hJ ha hb h i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane
end
