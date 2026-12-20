module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SphereTrace
import Mathlib.Tactic.Ring

/-! Sphere traces for continuity/small.md, lines 43–58, and
embedding/association/harmonic.md, lines 27–57. Apply the linear
functional after multiplying the sphere identity by each square.
The two-axis calculation allows the set of remaining axes to be empty. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Invariant

open Longitudinal

variable {N : ℕ+} {x y z : Fin N} {E : (Spin N → ℝ) →ₗ[ℝ] ℝ}

private theorem sum_axes (x : Fin N) (f : Fin N → ℝ) (c : ℝ) (h : ∀ a, x ≠ a → f a = c) :
    (∑ a, f a) = f x + ((N.val : ℝ) - 1) * c := by
  have he (a) (ha : a ∈ Finset.univ.erase x) := h a (Finset.mem_erase.mp ha).1.symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), Finset.sum_congr rfl he,
    Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ, Fintype.card_fin, Nat.cast_sub (show 1 ≤ N.val from N.property), Nat.cast_one]

private theorem trace_square (h : Invariant x E) (hxy : x ≠ y) :
    E (axisValue x ^ 2) + ((N.val : ℝ) - 1) * E (axisValue y ^ 2) = E 1 := by
  have ht := congrArg E (sum_axisValue_sq N)
  rw [map_sum, sum_axes x _ _ (fun _ ha => h.side_square hxy ha)] at ht
  exact ht

private theorem trace_main (h : Invariant x E) (hxy : x ≠ y) :
    E (axisValue x ^ 4) + ((N.val : ℝ) - 1) * E (axisValue x ^ 2 * axisValue y ^ 2) =
      E (axisValue x ^ 2) := by
  have ht := axis_trace E (axisValue x ^ 2)
  rw [sum_axes x _ _ (fun _ ha => h.main_side hxy ha), ← pow_add] at ht
  exact ht

private theorem trace_side (h : Invariant x E) (hxy : x ≠ y) :
    E (axisValue x ^ 2 * axisValue y ^ 2) + (((N.val : ℝ) + 1)/3) * E (axisValue y ^ 4) =
      E (axisValue y ^ 2) := by
  have hy : y ∈ Finset.univ.erase x :=
    Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩
  have he (a) (ha : a ∈ (Finset.univ.erase x).erase y) :
      E (axisValue y ^ 2 * axisValue a ^ 2) = E (axisValue y ^ 4)/3 := by
    obtain ⟨hay, ha⟩ := Finset.mem_erase.mp ha
    exact h.cross hxy (Finset.mem_erase.mp ha).1.symm hay.symm
  have ht := axis_trace E (axisValue y ^ 2)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase _ _ hy,
    Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hy,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
    Nat.sub_sub, Nat.cast_sub (show 1 + 1 ≤ N.val by omega), Nat.cast_add, Nat.cast_one,
    mul_comm (axisValue y ^ 2) (axisValue x ^ 2), ← pow_add] at ht
  rw [← ht]
  ring

theorem moments_one (h : Invariant x E) (hxy : x ≠ y) :
    Moments E (axisValue x) (axisValue y) 0 (N.val : ℝ) 1 where
  square := h.trace_square hxy
  main := h.trace_main hxy
  side := h.trace_side hxy
  xy := h.xy hxy
  xxxy := h.xxxy hxy
  xyyy := h.xyyy hxy
  extra := by simp
  extra_sq := by norm_num
  extra_xx := by simp
  extra_yy := by simp
  extra_xy := by simp

theorem moments_two (h : Invariant x E) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Moments E (axisValue x) (axisValue y) (axisValue z ^ 2) (N.val : ℝ) 2 := by
  have h₁ := h.moments_one hxy
  refine ⟨h₁.square, h₁.main, h₁.side, h₁.xy, h₁.xxxy, h₁.xyyy, ?_, ?_, ?_, ?_,
    h.extra_xy hxy hxz hyz⟩
  · rw [h.side_square hxy hxz]
    ring
  · rw [← pow_mul, show 2 * 2 = (4 : ℕ) from rfl, h.side_fourth hxy hxz]
    ring
  · rw [mul_comm, h.main_side hxy hxz]
    ring
  · rw [mul_comm, h.cross hxy hxz hyz]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Invariant
end
