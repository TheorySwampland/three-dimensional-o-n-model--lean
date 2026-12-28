module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Matrix

/-!
# A magnetic word and the derivative at a single site
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd

open StatisticalMechanics Stiffness FixedCenter.Large.Wick
open MeasureTheory Filter
open scoped Topology InnerProductSpace

open Positive.Plane (field axis axis_inner)

variable {V ι : Type} [Fintype V] (k : ι → Fin (2 : ℕ+)) (p : ι → V → ℝ)

def leg (a : Fin (2 : ℕ+)) (q : V → ℝ) (z : V → SpinSpace 2) : ℝ :=
  ∑ i, q i * z i a

def word (s : Finset ι) (z : V → SpinSpace 2) : ℝ :=
  ∏ j ∈ s, leg (k j) (p j) z

theorem continuous_leg (a : Fin (2 : ℕ+)) (q : V → ℝ) : Continuous (leg a q) := by
  unfold leg
  fun_prop

theorem continuous_word (s : Finset ι) : Continuous (word k p s) :=
  continuous_finsetProd _ fun _ _ => continuous_leg _ _

variable [DecidableEq V]

theorem leg_deriv (a : Fin (2 : ℕ+)) (q : V → ℝ) (i : V) (z : V → SpinSpace 2) :
    HasFDerivAt (fun w => leg a q (Function.update z i w))
      (q i • innerSL ℝ (axis a)) (z i) := by
  let c := ∑ j ∈ Finset.univ.erase i, q j * z j a
  have he : (fun w => leg a q (Function.update z i w)) =
      fun w => q i * innerSL ℝ (axis a) w + c := by
    funext w
    rw [leg, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    change _ = q i * ⟪axis a, w⟫_ℝ + c
    rw [axis_inner]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
  rw [he]
  exact ((innerSL ℝ (axis a)).hasFDerivAt.const_mul (q i)).add_const c

variable [DecidableEq ι]

def slope (s : Finset ι) (i : V) (z : V → SpinSpace 2) : SpinSpace 2 →L[ℝ] ℝ :=
  ∑ j ∈ s, word k p (s.erase j) z • (p j i • innerSL ℝ (axis (k j)))

omit [DecidableEq V] in
theorem continuous_slope (s : Finset ι) (i : V) : Continuous (slope k p s i) :=
  continuous_finsetSum _ fun j _ => (continuous_word k p (s.erase j)).smul continuous_const

theorem word_deriv (s : Finset ι) (i : V) (z : V → SpinSpace 2) :
    HasFDerivAt (fun w => word k p s (Function.update z i w)) (slope k p s i z) (z i) := by
  have h := HasFDerivAt.finsetProd (u := s)
    (g := fun j w => leg (k j) (p j) (Function.update z i w))
    (fun j _ => leg_deriv (k j) (p j) i z)
  simpa only [Function.update_eq_self, slope, word] using h

omit [DecidableEq V] in
theorem slope_apply (s : Finset ι) (i : V) (z : V → SpinSpace 2) (a : Fin (2 : ℕ+)) :
    slope k p s i z (axis a) =
      ∑ j ∈ s, (if k j = a then p j i else 0) * word k p (s.erase j) z := by
  rw [slope, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_apply, smul_eq_mul]
  change _ * (_ * ⟪axis (k j), axis a⟫_ℝ) = _
  rw [axis_inner]
  by_cases hj : k j = a
  · rw [ite_eq_left hj, hj, axis, PiLp.single_eq_same, mul_one, mul_comm]
  · rw [ite_eq_right hj, axis, PiLp.single_eq_of_ne _ hj _, mul_zero, mul_zero, zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd
end
