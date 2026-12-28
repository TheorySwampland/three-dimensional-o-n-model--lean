module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Matrix
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Path

/-! Transfer a monotone bound for weakened partition functions to marked open paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open StatisticalMechanics.Stiffness
open scoped InnerProductSpace

variable {V E : Type} [Fintype V] [Fintype E]

open Predict (openPath openKernel)

variable [DecidableEq V] (x y : E → V) (J : E → ℝ) (a b : V → ℝ)

theorem M_vertical (i : V) :
    M x y J a b 1 i =
      ∑ j, b j * openKernel (matrix x y J) (field a b) i j := by
  have h := Predict.mean_spin (h := field a b) (matrix_symm x y J) (axis 1) i
  rw [energy] at h
  simp only [axis_field] at h
  simp only [axis_inner] at h
  exact h.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)

theorem K_parallel (i j : V) :
    Slab.kernel (N := 2) 0 1 x y J a i j = openKernel (matrix x y J) (field a 0) i j := by
  have h := Predict.mean_pair (h := field a 0) (matrix_symm x y J)
    (e := axis 1) (fun k => axis_field a 0 k) (axis 1) i j
  rw [energy, action_zero, axis_self, one_mul] at h
  simp only [axis_inner] at h
  exact h

theorem vacuum_one :
    Predict.vacuum (matrix x y J) (field a b) 1 = Z x y J a b := by
  rw [Predict.vacuum_one, energy, Z]

variable {J a b} {a' b' : V → ℝ} {q : (V → ℝ) → ℝ}

theorem path_ratio (hJ : 0 ≤ J)
    (hq : ∀ r, 0 ≤ r → 0 ≤ q r) (hm : ∀ r s, 0 ≤ r → r ≤ s → q r ≤ q s)
    (h : ∀ r : V → ℝ, 0 ≤ r →
      Z x y (scaled x y J r) (attenuate r a') (attenuate r b') ≤
      q r * Z x y (scaled x y J r) (attenuate r a) (attenuate r b))
    (i j : V) :
    openPath (matrix x y J) (field a' b') i j 1 ≤
      q 1 * openPath (matrix x y J) (field a b) i j 1 := by
  refine Color.path_le_mul (g := Mark.pin (Predict.vacuum (matrix x y J) (field a b)) j)
    (g' := Mark.pin (Predict.vacuum (matrix x y J) (field a' b')) j)
    (matrix_nonneg x y hJ) (fun _ _ => le_rfl)
    (Predict.continuous_pin_vacuum j) (Predict.continuous_pin_vacuum j)
    (Predict.pin_vacuum_nonneg j) (ρ := q) hq ?_ ?_ i (fun _ => zero_le_one)

  · intro r hr k t ht
    refine hm _ _ (Color.update_nonneg' hr ht.1) ?_
    intro z
    by_cases hz : z = k
    · subst z
      simpa using ht.2
    · rw [Function.update_of_ne hz]
  · intro z r hr
    unfold Mark.pin
    split
    · rw [vacuum_eq, vacuum_eq, mul_left_comm (q r)]
      exact mul_le_mul_of_nonneg_left (h r hr) (Predict.radius_nonneg _)
    rw [mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane
end
