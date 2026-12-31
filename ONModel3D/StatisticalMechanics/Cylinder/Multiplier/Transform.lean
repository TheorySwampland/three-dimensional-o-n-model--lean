module

public import ONModel3D.StatisticalMechanics.Cylinder.Multiplier.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Prism
import Mathlib.Tactic

/-! Fourier expansion of the average over every translate of a cube and normalization of its symbol. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Multiplier

open Shape
open scoped ComplexConjugate
open Finset
open Typical (cube cube_card cube_nonempty)
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (character transform power character_comm character_add
  character_neg sum_power)

variable {N L : ℕ+} {β ρ m t : ℝ} {r : ℕ} [NeZero r] {n : ℕ}

theorem W_nonneg (n : ℕ) (p : Box L r) : 0 ≤ W L r n p :=
  Complex.normSq_nonneg _

theorem W_neg (n : ℕ) (p : Box L r) : W L r n (-p) = W L r n p := by
  have he : symbol L r n (-p) = conj (symbol L r n p) := by
    simp only [symbol, character_comm (-p), character_neg, character_comm p,
      map_mul, map_inv₀, map_natCast, map_sum]
  rw [W, he, Complex.normSq_conj, W]

theorem norm_symbol_le (n : ℕ) (p : Box L r) : ‖symbol L r n p‖ ≤ 1 := by
  rw [symbol, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity :
    0 ≤ ((cube n).card : ℝ)⁻¹)).trans ?_
  simp only [norm_character, sum_const, nsmul_eq_mul, mul_one]
  exact inv_mul_le_one_of_le₀ le_rfl (by positivity)

theorem W_le_one (n : ℕ) (p : Box L r) : W L r n p ≤ 1 := by
  rw [W, Complex.normSq_eq_norm_sq]
  exact pow_le_one₀ (norm_nonneg _) (norm_symbol_le n p)

theorem power_sum (f : Box L r → ℝ) :
    ∑ p, power f p = volume L r * ∑ x, f x ^ 2 := by
  rw [sum_power, volume]
  push_cast
  ring

open Typical.Sample (uniform uniform_sq)

theorem sum_W (r : ℕ) [NeZero r] (hn : 0 < n) (hL : n ≤ L.val) :
    ∑ p : Box L r, W L r n p = volume L r / (n : ℝ) ^ 3 := by
  let S := (cube n).image (prismMap (r * L.val) L.val)
  have hi := Typical.cube_inj (Nat.le_mul_of_pos_left L.val (NeZero.pos r)) hL
  have hc : S.card = (cube n).card := card_image_of_injOn hi
  have he (p : Box L r) : symbol L r n p = transform (uniform S) p := by
    simp only [transform, uniform, apply_ite Complex.ofReal, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_zero, ite_mul, zero_mul, ← sum_filter,
      filter_mem_eq_inter, univ_inter, ← Finset.mul_sum, hc]
    unfold S
    rw [symbol, sum_image hi]
  simp only [W, he]
  change ∑ p : Box L r, power (uniform S) p = _
  rw [power_sum, uniform_sq ((cube_nonempty hn).image _), hc, cube_card, Nat.cast_pow,
    div_eq_mul_inv]

def smooth (n : ℕ) (f : Box L r → ℝ) (x : Box L r) : ℝ :=
  ((cube n).card : ℝ)⁻¹ * ∑ y ∈ cube n, f (x + prismMap (r * L.val) L.val y)

theorem transform_translate (f : Box L r → ℝ) (a p : Box L r) :
    transform (fun x => f (x+a)) p = conj (character p a) * transform f p := by
  rw [transform, ← (Equiv.subRight a).sum_comp, transform, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Equiv.subRight_apply, sub_add_cancel, sub_eq_add_neg, character_add, character_neg]
  ring

theorem transform_smooth (n : ℕ) (f : Box L r → ℝ) (p : Box L r) :
    transform (smooth n f) p = conj (symbol L r n p) * transform f p := by
  unfold smooth symbol
  simp only [transform, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum, mul_assoc, sum_mul, ← Finset.mul_sum,
    map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun y _ => transform_translate f _ p

theorem smooth_square (n : ℕ) (f : Box L r → ℝ) :
    ∑ x, smooth n f x ^ 2 =
      ∑ p, W L r n p * (Complex.normSq (transform f p) / volume L r) := by
  have h := power_sum (smooth n f)
  simp only [power, transform_smooth, map_mul, Complex.normSq_conj] at h
  simp only [W, ← mul_div_assoc, ← sum_div]
  rw [h, mul_div_cancel_left₀ _ (volume_pos L (NeZero.pos r)).ne']

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Multiplier
end
