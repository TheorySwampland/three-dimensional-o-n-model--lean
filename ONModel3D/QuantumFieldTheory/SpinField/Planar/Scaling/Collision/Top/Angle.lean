module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! A right half-plane positivity condition forces divisibility by
the required power of the coordinate at the origin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top

open Filter
open scoped Topology ComplexConjugate Real

/-- The principal root of order at least two belongs to the closed
right half-plane, even on the negative real axis. -/
private theorem root_in_half_plane (x : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ w : ℂ, 0 ≤ w.re ∧ w ^ n = x := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := two_pos.trans_le hn'
  refine ⟨x ^ (↑((n : ℝ)⁻¹) : ℂ), ?_, ?_⟩
  · rw [Complex.cpow_ofReal_re, ← div_eq_mul_inv]
    refine mul_nonneg (by positivity) (Real.cos_nonneg_of_mem_Icc (abs_le.mp ?_))
    rw [abs_div, abs_of_pos hn0, div_le_div_iff₀ hn0 two_pos]
    exact mul_le_mul (Complex.abs_arg_le_pi x) hn' zero_le_two Real.pi_pos.le
  · rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    exact Complex.cpow_nat_inv_pow _ (by omega)

/-- After removing the vanishing lower coefficients, divide along the
ray t w by t^(k+d) and take the right limit at zero. -/
private theorem ray {d k : ℕ} (c : ℕ → ℂ)
    (h : ∀ z : ℂ, 0 ≤ z.re →
      0 ≤ ((∑ j ∈ Finset.range (d + 2), c j * z ^ j) * conj (z ^ d)).re)
    (hk : k < d + 2) (hl : ∀ j < k, c j = 0) (w : ℂ) (hw : 0 ≤ w.re) :
    0 ≤ (c k * w ^ k * conj (w ^ d)).re := by
  let f (t : ℝ) := ∑ j ∈ Finset.range (d + 2),
    t ^ (j - k) * (c j * w ^ j * conj (w ^ d)).re
  have hf : Continuous f := by unfold f; fun_prop
  have he : f 0 = (c k * w ^ k * conj (w ^ d)).re := by
    unfold f
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
    · simp
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · simp [hl j hlt]
      · rw [zero_pow (by omega : j - k ≠ 0), zero_mul]
  rw [← he]
  refine ge_of_tendsto ((hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hz : 0 ≤ ((t : ℂ) * w).re := by simpa [Complex.mul_re] using mul_nonneg ht'.le hw
  apply (mul_nonneg_iff_of_pos_left (pow_pos ht' (k + d))).mp
  refine (h _ hz).trans_eq ?_
  unfold f
  rw [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_or_ge j k with hj | hj
  · simp [hl j hj]
  rw [← mul_assoc (t ^ (k + d)), ← pow_add, show k + d + (j - k) = j + d by omega]
  have hp : c j * ((t : ℂ) * w) ^ j * conj (((t : ℂ) * w) ^ d) =
      ↑(t ^ (j + d)) * (c j * w ^ j * conj (w ^ d)) := by
    rw [mul_pow, mul_pow, map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_pow, pow_add,
      map_pow]
    ring
  rw [hp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The phase inequality for a polynomial of order at most d+1 forces
all powers below d−1 to vanish. -/
theorem angle_zero {d : ℕ} (c : ℕ → ℂ)
    (h : ∀ z : ℂ, 0 ≤ z.re →
      0 ≤ ((∑ j ∈ Finset.range (d + 2), c j * z ^ j) * conj (z ^ d)).re) :
    ∀ j, j + 2 ≤ d → c j = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    obtain ⟨w, hw, he⟩ := root_in_half_plane (-c k) (by omega : 2 ≤ d - k)
    have hr := ray c h (by omega : k < d + 2) (fun j hj => ih j hj (by omega)) w hw
    have hf : c k * w ^ k = -(w ^ d) := by
      rw [← neg_neg (c k), ← he, neg_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hf, neg_mul, Complex.mul_conj, Complex.neg_re, Complex.ofReal_re] at hr
    by_contra hne
    have hw' : w ≠ 0 := fun hh => by
      rw [hh, zero_pow (by omega : d - k ≠ 0)] at he
      exact hne (neg_eq_zero.mp he.symm)
    exact (neg_neg_of_pos (Complex.normSq_pos.mpr (pow_ne_zero d hw'))).not_ge hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top
