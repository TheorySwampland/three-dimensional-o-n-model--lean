module

public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Real quadratic factors of `X ^ (2 * (m + 1)) - 1` and the cosine sums of
a pair of reversed geometric series, as used for the transverse
monotonicity in infrared/decay.md, lines 117–135. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Polynomial
open scoped ComplexConjugate

/-- The side length of a cycle with `m` interior frequencies. -/
def len (m : ℕ) : ℕ := 2 * (m + 1)

def freq (m k : ℕ) : ℝ := 2 * Real.pi * k / len m

theorem len_pos (m : ℕ) : 0 < len m := by unfold len; omega

theorem len_ne (m : ℕ) : ((len m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (len_pos m).ne'

/-- The primitive root of unity on the cycle. -/
def root (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / len m)

theorem isPrimitiveRoot_root (m : ℕ) : IsPrimitiveRoot (root m) (len m) :=
  Complex.isPrimitiveRoot_exp _ (len_pos m).ne'

theorem root_pow (m k : ℕ) : root m ^ k = Complex.exp (freq m k * Complex.I) := by
  rw [root, ← Complex.exp_natCast_mul]
  apply congrArg Complex.exp
  unfold freq
  push_cast
  ring

theorem conj_root_pow (m k : ℕ) : conj (root m ^ k) = Complex.exp (-(freq m k * Complex.I)) := by
  rw [root_pow, ← Complex.exp_conj]
  apply congrArg Complex.exp
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

theorem root_mul_conj (m k : ℕ) : root m ^ k * conj (root m ^ k) = 1 := by
  rw [conj_root_pow, root_pow, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

theorem root_add_conj (m k : ℕ) :
    root m ^ k + conj (root m ^ k) = ((2 * Real.cos (freq m k) : ℝ) : ℂ) := by
  rw [conj_root_pow, root_pow, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos, neg_mul]
  push_cast
  ring

theorem conj_root_eq {m k : ℕ} (hk : k ≤ len m) : conj (root m ^ k) = root m ^ (len m - k) := by
  have h : root m ^ k * root m ^ (len m - k) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hk, (isPrimitiveRoot_root m).pow_eq_one]
  have h0 : root m ^ k ≠ 0 := fun h' => by
    rw [h', zero_mul] at h
    exact zero_ne_one h
  exact mul_left_cancel₀ h0 ((root_mul_conj m k).trans h.symm)

/-- The real quadratic with roots at the frequency `k` and its negative. -/
def quad (m k : ℕ) : ℝ[X] := X^2 - C (2 * Real.cos (freq m k)) * X + 1

theorem map_quad (m k : ℕ) : (quad m k).map Complex.ofRealHom =
    (X - C (root m ^ k)) * (X - C (conj (root m ^ k))) := by
  simp only [quad, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_mul, map_C, Polynomial.map_one, Complex.ofRealHom_eq_coe,
    ← root_add_conj, C_add]
  have h := congrArg (C : ℂ → ℂ[X]) (root_mul_conj m k)
  rw [C_mul, C_1] at h
  linear_combination -h

theorem quad_eq (m k : ℕ) : quad m k =
    (X - C (Real.cos (freq m k)))^2 + C (Real.sin (freq m k))^2 := by
  have h := congrArg (C : ℝ → ℝ[X]) (Real.sin_sq_add_cos_sq (freq m k))
  rw [C_add, C_pow, C_pow, C_1] at h
  have h2 : (C (2 * Real.cos (freq m k)) : ℝ[X]) = 2 * C (Real.cos (freq m k)) := by
    rw [C_mul]
    rfl
  rw [quad, h2]
  linear_combination -h

theorem prod_roots (m : ℕ) :
    ∏ k ∈ Finset.range (len m), (X - C (root m ^ k)) = (X^(len m) - 1 : ℂ[X]) := by
  have h := X_pow_sub_C_eq_prod (isPrimitiveRoot_root m) (len_pos m) (one_pow (len m))
  simpa only [mul_one, C_1] using h.symm

theorem root_half (m : ℕ) : root m ^ (m+1) = -1 := by
  rw [root_pow]
  have h : freq m (m+1) = Real.pi := by
    have hm : (m : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    unfold freq len
    push_cast
    field_simp
  rw [h, Complex.exp_pi_mul_I]

/-- The factorization over the real numbers. -/
theorem pow_sub_one_eq (m : ℕ) : (X^(len m) - 1 : ℝ[X]) =
    (X^2 - 1) * ∏ k ∈ Finset.range m, quad m (k+1) := by
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_one, Polynomial.map_prod, map_quad]
  rw [← prod_roots m]
  have hl : len m = (m+1) + (m+1) := two_mul _
  have hr : ∏ k ∈ Finset.range m, (X - C (root m ^ (m + 1 + (k+1)))) =
      ∏ k ∈ Finset.range m, (X - C (conj (root m ^ (k+1)))) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [conj_root_eq (by rw [hl]; omega)]
    congr 4
    rw [hl]
    omega
  rw [hl, Finset.prod_range_add, Finset.prod_range_succ', Finset.prod_range_succ' (n := m), hr,
    Finset.prod_mul_distrib, pow_zero, add_zero, root_half, C_neg, C_1]
  ring

/-- The cosine sum paired with the two orientations of a geometric series. -/
def wavePoly (m k : ℕ) : ℝ[X] :=
  ∑ x ∈ Finset.range (len m), C (Real.cos (freq m k * x)) * (X^x + X^(len m - x))

theorem cos_freq_eq (m k x : ℕ) :
    ((Real.cos (freq m k * x) : ℝ) : ℂ) =
      ((root m ^ k)^x + (conj (root m ^ k))^x) / 2 := by
  have h : freq m k * x = freq m (k * x) := by
    unfold freq
    push_cast
    ring
  have h' := root_add_conj m (k * x)
  rw [pow_mul, map_pow] at h'
  rw [h, h', Complex.ofReal_mul, Complex.ofReal_ofNat, mul_div_cancel_left₀ _ (two_ne_zero)]

theorem geometric (m : ℕ) {z : ℂ} (hz : z^(len m) = 1) :
    (∑ x ∈ Finset.range (len m), (C z * X)^x) * (1 - C z * X) = (1 - X^(len m) : ℂ[X]) := by
  have h := geom_sum_mul_neg (C z * X : ℂ[X]) (len m)
  rwa [mul_pow, ← C_pow, hz, C_1, one_mul] at h

theorem root_pow_len (m k : ℕ) : (root m ^ k)^(len m) = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, (isPrimitiveRoot_root m).pow_eq_one, one_pow]

theorem reversed (m : ℕ) {z : ℂ} (hz : z^(len m) = 1) :
    ∑ x ∈ Finset.range (len m), (C (z^x) * X^(len m - x) : ℂ[X]) =
      ∑ x ∈ Finset.range (len m), (C (z⁻¹) * X)^x + X^(len m) - 1 := by
  have h0 : z ≠ 0 := fun h => by
    rw [h, zero_pow (len_pos m).ne'] at hz
    exact zero_ne_one hz
  have hs : ∑ x ∈ Finset.range (len m + 1), (C (z^x) * X^(len m - x) : ℂ[X]) =
      ∑ x ∈ Finset.range (len m + 1), (C (z⁻¹) * X)^x := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : x ≤ len m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    rw [mul_pow, ← C_pow, Nat.add_sub_cancel, Nat.sub_sub_self hx']
    have he : z^(len m - x) = z⁻¹^x := by
      rw [inv_pow]
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_add, Nat.sub_add_cancel hx', hz])
    rw [he]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hz, Nat.sub_self, pow_zero, mul_one, C_1,
    mul_pow, ← C_pow, inv_pow, hz, inv_one, C_1, one_mul] at hs
  linear_combination hs

theorem wavePoly_mul (m k : ℕ) :
    wavePoly m k * quad m k = (1 - X^(len m)) * (1 - X^2) := by
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  let z := root m ^ k
  have hz : z^(len m) = 1 := root_pow_len m k
  have hw : (conj z)^(len m) = 1 := by rw [← map_pow, hz, map_one]
  have hzw : z * conj z = 1 := root_mul_conj m k
  have hi : z⁻¹ = conj z := inv_eq_of_mul_eq_one_right hzw
  have hj : (conj z)⁻¹ = z := inv_eq_of_mul_eq_one_left hzw
  let G := ∑ x ∈ Finset.range (len m), (C z * X : ℂ[X])^x
  let H := ∑ x ∈ Finset.range (len m), (C (conj z) * X : ℂ[X])^x
  have hg : G * (1 - C z * X) = 1 - X^(len m) := geometric m hz
  have hh : H * (1 - C (conj z) * X) = 1 - X^(len m) := geometric m hw
  have hp : (wavePoly m k).map Complex.ofRealHom = G + H + X^(len m) - 1 := by
    have hc (x : ℕ) : (C ((Real.cos (freq m k * x) : ℝ) : ℂ) : ℂ[X]) =
        C (1/2) * (C (z^x) + C ((conj z)^x)) := by
      rw [cos_freq_eq, ← C_add, ← C_mul]
      congr 1
      ring
    simp only [wavePoly, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_add,
      Polynomial.map_pow, map_X, Complex.ofRealHom_eq_coe, hc]
    have h1 := reversed m hz
    have h2 := reversed m hw
    rw [hi] at h1
    rw [hj] at h2
    have hG : G = ∑ x ∈ Finset.range (len m), (C (z^x) * X^x : ℂ[X]) :=
      Finset.sum_congr rfl fun x _ => by rw [mul_pow, ← C_pow]
    have hH : H = ∑ x ∈ Finset.range (len m), (C ((conj z)^x) * X^x : ℂ[X]) :=
      Finset.sum_congr rfl fun x _ => by rw [mul_pow, ← C_pow]
    have hs : ∑ x ∈ Finset.range (len m),
        C (1/2) * (C (z^x) + C ((conj z)^x)) * (X^x + X^(len m - x) : ℂ[X]) =
        C (1/2) * (∑ x ∈ Finset.range (len m), (C (z^x) * X^x : ℂ[X]) +
          ∑ x ∈ Finset.range (len m), (C ((conj z)^x) * X^x : ℂ[X]) +
          ∑ x ∈ Finset.range (len m), (C (z^x) * X^(len m - x) : ℂ[X]) +
          ∑ x ∈ Finset.range (len m), (C ((conj z)^x) * X^(len m - x) : ℂ[X])) := by
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have h2' : (C (1/2) : ℂ[X]) * 2 = 1 := by
      rw [show (2 : ℂ[X]) = C 2 from rfl, ← C_mul]
      norm_num
    rw [hs, ← hG, ← hH, h1, h2]
    linear_combination (G + H + X^(len m) - 1) * h2'
  have hq : (quad m k).map Complex.ofRealHom = (1 - C z * X) * (1 - C (conj z) * X) := by
    rw [map_quad]
    have h := congrArg (C : ℂ → ℂ[X]) hzw
    rw [C_mul, C_1] at h
    change (X - C z) * (X - C (conj z)) = _
    linear_combination (1 - X^2) * h
  rw [Polynomial.map_mul, hp, hq]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_one]
  have h := congrArg (C : ℂ → ℂ[X]) hzw
  rw [C_mul, C_1] at h
  linear_combination (1 - C (conj z) * X) * hg + (1 - C z * X) * hh -
    (1 - X^(len m)) * X^2 * h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
