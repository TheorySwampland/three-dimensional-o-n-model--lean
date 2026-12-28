module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Action
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Axis

/-! Read the two-component action and arbitrary radial contractions in the open-path representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open StatisticalMechanics.Stiffness
open scoped InnerProductSpace

variable {V E : Type} [Fintype V] [Fintype E]

variable [DecidableEq V]

def directed (x y : E → V) (J : E → ℝ) (i j : V) : ℝ :=
  ∑ e, if x e = i ∧ y e = j then J e else 0

def matrix (x y : E → V) (J : E → ℝ) (i j : V) : ℝ :=
  directed x y J i j + directed y x J i j

variable (x y : E → V) (J : E → ℝ)

omit [Fintype V] in
theorem matrix_symm (i j : V) : matrix x y J i j = matrix x y J j i := by
  unfold matrix
  rw [add_comm]
  simp only [directed, and_comm]

omit [Fintype V] in
theorem matrix_nonneg {J : E → ℝ} (hJ : 0 ≤ J) (i j : V) : 0 ≤ matrix x y J i j := by
  unfold matrix directed
  apply add_nonneg <;> refine Finset.sum_nonneg fun e _ => ?_ <;> exact ite_nonneg (hJ e) le_rfl

private theorem directed_sum (f : V → V → ℝ) :
    (∑ i, ∑ j, directed x y J i j * f i j) = ∑ e, J e * f (x e) (y e) := by
  have h (i : V) : (∑ j, directed x y J i j * f i j) =
      ∑ e, if x e = i then J e * f i (y e) else 0 := by
    simp only [directed, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : x e = i <;> simp [he, ite_mul]
  simp only [h]
  rw [Finset.sum_comm]
  simp

theorem matrix_sum (v : V → SpinSpace 2) :
    (∑ i, ∑ j, matrix x y J i j * ⟪v i, v j⟫_ℝ) / 2 =
      ∑ e, J e * ⟪v (x e), v (y e)⟫_ℝ := by
  simp only [matrix, add_mul, Finset.sum_add_distrib]
  rw [directed_sum x y J (fun i j => ⟪v i,v j⟫_ℝ),
    directed_sum y x J (fun i j => ⟪v i,v j⟫_ℝ)]
  have h (e : E) : ⟪v (y e),v (x e)⟫_ℝ = ⟪v (x e),v (y e)⟫_ℝ := real_inner_comm _ _
  simp only [h]
  ring

def axis (k : Fin (2 : ℕ+)) : SpinSpace 2 := EuclideanSpace.single k 1

theorem axis_inner (k : Fin (2 : ℕ+)) (v : SpinSpace 2) : ⟪axis k, v⟫_ℝ = v k := by
  rw [axis, EuclideanSpace.inner_single_left]
  simp

def field (a b : V → ℝ) (i : V) : SpinSpace 2 := a i • axis 0 + b i • axis 1

omit [Fintype V] [DecidableEq V] in
theorem field_inner (a b : V → ℝ) (i : V) (v : SpinSpace 2) :
    ⟪field a b i, v⟫_ℝ = a i * v 0 + b i * v 1 := by
  simp only [field, inner_add_left, real_inner_smul_left, axis_inner]

omit [Fintype V] [DecidableEq V] in
theorem axis_field (a b : V → ℝ) (i : V) : ⟪axis 1, field a b i⟫_ℝ = b i := by
  rw [real_inner_comm, field_inner]
  have h₀ : axis 1 (0 : Fin (2 : ℕ+)) = 0 :=
    PiLp.single_eq_of_ne 2 (show (0 : Fin (2 : ℕ+)) ≠ 1 by decide) _
  have h₁ : axis 1 (1 : Fin (2 : ℕ+)) = 1 := PiLp.single_eq_same _ _ _
  rw [h₀, h₁, mul_zero, zero_add, mul_one]

theorem axis_self : ⟪axis 1, axis 1⟫_ℝ = 1 := by
  rw [axis_inner]
  exact PiLp.single_eq_same _ _ _

theorem energy (a b : V → ℝ) :
    Predict.energyOf (matrix x y J) (field a b) = action x y J a b := by
  funext σ
  simp only [Predict.energyOf, Predict.action, matrix_sum, field_inner,
    action, Slab.act, Capacity.exchange, LeeYang.projection, Finset.sum_add_distrib, add_assoc]

def scaled (x y : E → V) (J : E → ℝ) (r : V → ℝ) (e : E) :=
  J e * |r (x e)| * |r (y e)|

def attenuate (r a : V → ℝ) (i : V) := |r i| * a i

theorem energy_scaled (a b r : V → ℝ) (σ : V → Spin 2) :
    Predict.action (matrix x y J) (field a b) (Predict.joined (r,σ)) =
      action x y (scaled x y J r) (attenuate r a) (attenuate r b) σ := by
  rw [Predict.action, matrix_sum]
  simp only [action, Slab.act, Capacity.exchange, LeeYang.projection, scaled, attenuate,
    Predict.joined, real_inner_smul_left, real_inner_smul_right, field_inner,
    mul_add, Finset.sum_add_distrib, mul_assoc, mul_left_comm, mul_comm, add_assoc]

theorem vacuum_eq (a b r : V → ℝ) :
    Predict.vacuum (matrix x y J) (field a b) r = Predict.radius 2 r *
      Z x y (scaled x y J r) (attenuate r a) (attenuate r b) := by
  simp only [Predict.vacuum, Predict.shell, Predict.total, energy_scaled, one_mul, Z,
    LeeYang.partition]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane
end
