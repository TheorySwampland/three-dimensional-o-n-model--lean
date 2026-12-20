module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisReading
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.OddReading
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.EqualSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Transverse symmetry in continuity/small.md, lines 43–58, and
embedding/association/harmonic.md, lines 27–57. A permutation exchanges
transverse moments. Summing both fourth powers after the bisector change
of coordinates identifies their mixed moment using only two transverse axes. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open Longitudinal StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {x y z : Fin N} {E : (Spin N → ℝ) →ₗ[ℝ] ℝ}

def Invariant (x : Fin N) (E : (Spin N → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, (∀ v, U v x = v x) →
    ∀ {F : Spin N → ℝ}, DegreeLE 4 F → E (F ∘ rotateSpin U) = E F

namespace Invariant

private theorem swap_powers (h : Invariant x E) (hxy : x ≠ y) (hxz : x ≠ z)
    (k l : ℕ) (hkl : k + l ≤ 4) :
    E (axisValue x ^ k * axisValue z ^ l) = E (axisValue x ^ k * axisValue y ^ l) := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap y z)
  have hu (v : SpinSpace N) : U v x = v x := by
    change v (Equiv.swap y z x) = _
    rw [Equiv.swap_apply_of_ne_of_ne hxy hxz]
  have hd : DegreeLE 4 (axisValue x ^ k * axisValue y ^ l) :=
    (((degree_axisValue x).pow k).mul ((degree_axisValue y).pow l)).mono (by omega)
  refine Eq.trans ?_ (h U hu hd)
  apply congrArg E
  funext s
  change (s.val x)^k * (s.val z)^l = (U s.val x)^k * (U s.val y)^l
  rw [hu]
  change _ = (s.val x)^k * (s.val (Equiv.swap y z y))^l
  rw [Equiv.swap_apply_left]

theorem side_square (h : Invariant x E) (hxy : x ≠ y) (hxz : x ≠ z) :
    E (axisValue z ^ 2) = E (axisValue y ^ 2) := by
  simpa only [pow_zero, one_mul] using h.swap_powers hxy hxz 0 2 (by decide)

theorem side_fourth (h : Invariant x E) (hxy : x ≠ y) (hxz : x ≠ z) :
    E (axisValue z ^ 4) = E (axisValue y ^ 4) := by
  simpa only [pow_zero, one_mul] using h.swap_powers hxy hxz 0 4 (by decide)

theorem main_side (h : Invariant x E) (hxy : x ≠ y) (hxz : x ≠ z) :
    E (axisValue x ^ 2 * axisValue z ^ 2) = E (axisValue x ^ 2 * axisValue y ^ 2) :=
  h.swap_powers hxy hxz 2 2 le_rfl

private theorem bisector_fourth {c Y Z : ℝ} (hc : c^2 + c^2 = 1) :
    (c*Y+c*Z)^4 + (c*Y-c*Z)^4 = (1/2 : ℝ) * (Y^4 + 6 * (Y^2 * Z^2) + Z^4) := by
  have h₄ : c^4 = 1/4 := by
    linear_combination (c^2/2 + 1/4) * hc
  linear_combination 2 * (Y^4 + 6 * (Y^2 * Z^2) + Z^4) * h₄

theorem cross (h : Invariant x E) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    E (axisValue y ^ 2 * axisValue z ^ 2) = E (axisValue y ^ 4) / 3 := by
  let U := oblique hyz oblique_equal_unit
  have hu : ∀ v, U v x = v x := oblique_other hyz oblique_equal_unit hxy hxz
  have hd (i : Fin N) : DegreeLE 4 (axisValue i ^ 4) := (degree_axisValue i).pow 4
  have he : (axisValue y ^ 4) ∘ rotateSpin U + (axisValue z ^ 4) ∘ rotateSpin U =
      (1/2 : ℝ) • (axisValue y ^ 4 + (6 : ℝ) • (axisValue y ^ 2 * axisValue z ^ 2) +
        axisValue z ^ 4) := by
    funext s
    change (U s.val y)^4 + (U s.val z)^4 =
      1/2 * ((s.val y)^4 + 6 * ((s.val y)^2 * (s.val z)^2) + (s.val z)^4)
    rw [oblique_first, oblique_second]
    exact bisector_fourth oblique_equal_unit
  have ht := congrArg E he
  rw [map_add, h U hu (hd y), h U hu (hd z), map_smul, map_add, map_add, map_smul,
    smul_eq_mul, smul_eq_mul, h.side_fourth hxy hxz] at ht
  linarith only [ht]

private theorem odd_zero (h : Invariant x E) (hxy : x ≠ y) {F : Spin N → ℝ}
    (hd : DegreeLE 4 F) (ho : ∀ s, F (rotateSpin (axisFlip y) s) = -F s) :
    E F = 0 := by
  have he := h (axisFlip y) (axisFlip_other hxy) hd
  rw [show F ∘ rotateSpin (axisFlip y) = -F from funext ho, map_neg] at he
  exact eq_zero_of_neg_eq he

theorem xy (h : Invariant x E) (hxy : x ≠ y) :
    E (axisValue x * axisValue y) = 0 := by
  refine h.odd_zero hxy (((degree_axisValue x).mul (degree_axisValue y)).mono (by decide)) ?_
  intro s
  simp only [Pi.mul_apply, axisValue_flip_other hxy, axisValue_flip_self, mul_neg]

theorem xxxy (h : Invariant x E) (hxy : x ≠ y) :
    E (axisValue x ^ 3 * axisValue y) = 0 := by
  refine h.odd_zero hxy (((degree_axisValue x).pow 3).mul (degree_axisValue y)) ?_
  intro s
  simp only [Pi.mul_apply, Pi.pow_apply, axisValue_flip_other hxy, axisValue_flip_self, mul_neg]

theorem xyyy (h : Invariant x E) (hxy : x ≠ y) :
    E (axisValue x * axisValue y ^ 3) = 0 := by
  refine h.odd_zero hxy ((degree_axisValue x).mul ((degree_axisValue y).pow 3)) ?_
  intro s
  simp only [Pi.mul_apply, Pi.pow_apply, axisValue_flip_other hxy, axisValue_flip_self,
    Odd.neg_pow (by decide : Odd 3), mul_neg]

theorem extra_xy (h : Invariant x E) (hxy : x ≠ y) (_hxz : x ≠ z) (hyz : y ≠ z) :
    E (axisValue z ^ 2 * (axisValue x * axisValue y)) = 0 := by
  refine h.odd_zero hxy (((degree_axisValue z).pow 2).mul
    ((degree_axisValue x).mul (degree_axisValue y))) ?_
  intro s
  simp only [Pi.mul_apply, Pi.pow_apply, axisValue_flip_other hyz.symm,
    axisValue_flip_other hxy, axisValue_flip_self, mul_neg]

end Invariant
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
