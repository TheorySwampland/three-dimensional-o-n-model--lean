module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisReading
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sphere traces in longitudinal-zero/short.md, lines 17–28.
Multiply the sphere identity by the given reading before applying the
linear map. The transverse coordinates can then be counted in its range. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open StatisticalMechanics.PhaseDiagram

theorem sum_axisValue_sq (N : ℕ+) : (∑ a : Fin N, axisValue a ^ 2) = 1 := by
  funext s
  rw [Finset.sum_apply]
  exact PolynomialField.spin_unit N s

variable {N : ℕ+} {x y z : Fin N} {V : Type*} [AddCommGroup V] [Module ℝ V]
  (W : (Spin N → ℝ) →ₗ[ℝ] V)

theorem axis_trace (F : Spin N → ℝ) : (∑ a : Fin N, W (F * axisValue a ^ 2)) = W F := by
  rw [← map_sum, ← Finset.mul_sum, sum_axisValue_sq, mul_one]

private theorem sum_remaining_axes {S : Finset (Fin N)} {r : ℕ} (hy : y ∈ S)
    (hc : S.card = N.val - r) (f : Fin N → V) (h : ∀ a ∈ S, f a = f y) :
    (∑ a ∈ S, f a) = ((N.val : ℝ) - r) • f y := by
  have hs := Finset.card_pos.mpr (show S.Nonempty from ⟨y, hy⟩)
  have hr : r ≤ N.val := by omega
  rw [Finset.sum_congr rfl h, Finset.sum_const, hc, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub hr]

theorem axis_square_trace (hxy : x ≠ y) (h1 : W 1 = 0)
    (h : ∀ a, x ≠ a → W (axisValue a ^ 2) = W (axisValue y ^ 2)) :
    W (axisValue x ^ 2) + ((N.val : ℝ) - 1) • W (axisValue y ^ 2) = 0 := by
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩
  have hs := sum_remaining_axes hy (r := 1) (by simp)
    (fun a => W (axisValue a ^ 2)) (fun a ha => h a (Finset.mem_erase.mp ha).1.symm)
  have ht := congrArg W (sum_axisValue_sq N)
  rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hs, Nat.cast_one, h1] at ht
  exact ht

theorem axis_mixed_trace (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (k : ℕ)
    (h : ∀ a, x ≠ a → z ≠ a →
      W (axisValue x ^ k * axisValue z * axisValue a ^ 2) =
        W (axisValue x ^ k * axisValue z * axisValue y ^ 2))
    (h3 : W (axisValue x ^ k * axisValue z ^ 3) =
      (3 : ℝ) • W (axisValue x ^ k * axisValue z * axisValue y ^ 2)) :
    W (axisValue x ^ k * axisValue z * axisValue y ^ 2) =
      (1 / ((N.val : ℝ) + 1)) •
        (W (axisValue x ^ k * axisValue z) - W (axisValue x ^ (k+2) * axisValue z)) := by
  have hz : z ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxz.symm, Finset.mem_univ _⟩
  have hy : y ∈ (Finset.univ.erase x).erase z := Finset.mem_erase.mpr
    ⟨hyz, Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩⟩
  have hc : ((Finset.univ.erase x).erase z).card = N.val - 2 := by
    rw [Finset.card_erase_of_mem hz, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
  have hs := sum_remaining_axes hy hc (fun a => W (axisValue x ^ k * axisValue z * axisValue a ^ 2))
    (fun a ha => h a (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1.symm
      (Finset.mem_erase.mp ha).1.symm)
  have hx : axisValue x ^ k * axisValue z * axisValue x ^ 2 =
      axisValue x ^ (k+2) * axisValue z := by rw [pow_add, mul_right_comm]
  have hz' : axisValue x ^ k * axisValue z * axisValue z ^ 2 =
      axisValue x ^ k * axisValue z ^ 3 := by rw [mul_assoc, pow_succ' (axisValue z) 2]
  have ht := axis_trace W (axisValue x ^ k * axisValue z)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase _ _ hz,
    hs, Nat.cast_ofNat, hx, hz', h3, ← add_smul,
    show (3 : ℝ) + (N.val - 2) = N.val + 1 by ring] at ht
  rw [← ht, add_sub_cancel_left, smul_smul, one_div_mul_cancel (by positivity), one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
