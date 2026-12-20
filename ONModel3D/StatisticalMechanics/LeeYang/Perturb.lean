module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! The univariate strict perturbation in continuity/cone-heat.md, lines 38–43.
Off the real axis the imaginary part of the logarithmic derivative has strict
sign. On the real axis its derivative has strict sign away from the old roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Polynomial

def perturb (c : ℝ) (p : ℝ[X]) : ℝ[X] := p + C c * p.derivative

theorem natDegree_perturb (c : ℝ) (p : ℝ[X]) : (perturb c p).natDegree = p.natDegree := by
  by_cases h : p.natDegree = 0
  · simp [perturb, derivative_eq_zero.mpr h]
  exact natDegree_add_eq_left_of_natDegree_lt
    ((natDegree_C_mul_le _ _).trans_lt (natDegree_derivative_lt h))

variable {p : ℝ[X]} {c : ℝ}

private theorem log_ratio_strict (hs : p.Splits) (hd : p.natDegree ≠ 0)
    {z : ℂ} (hz : z.im ≠ 0) (hx : (p.map Complex.ofRealHom).eval z ≠ 0) :
    ((p.map Complex.ofRealHom).derivative.eval z /
      (p.map Complex.ofRealHom).eval z).im * z.im < 0 := by
  classical
  rw [(hs.map _).eval_derivative_div_eval_of_ne_zero hx, hs.roots_map,
    Multiset.map_map, Finset.sum_multiset_map_count, Complex.im_sum, Finset.sum_mul]
  refine Finset.sum_neg (fun x hx => ?_) (Multiset.toFinset_nonempty.mpr (hs.roots_ne_zero hd))
  have hn : z - (x : ℂ) ≠ 0 := sub_ne_zero.mpr fun h => hz (by rw [h, Complex.ofReal_im])
  have hp : (0 : ℝ) < p.roots.count x :=
    Nat.cast_pos.mpr (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx))
  change ((p.roots.count x) • (1 / (z - (x : ℂ)))).im * z.im < 0
  rw [Complex.im_nsmul, nsmul_eq_mul, one_div, Complex.inv_im, Complex.sub_im,
    Complex.ofReal_im, sub_zero, mul_assoc, div_mul_eq_mul_div, neg_mul, ← sq]
  exact mul_neg_of_pos_of_neg hp (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hz))
    (Complex.normSq_pos.mpr hn))

theorem splits_perturb (c : ℝ) (hs : p.Splits) : (perturb c p).Splits := by
  by_cases hd : p.natDegree = 0
  · exact Splits.of_natDegree_eq_zero ((natDegree_perturb c p).trans hd)
  by_cases hc : c = 0
  · simpa [perturb, hc] using hs
  apply Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
  intro z hz
  by_contra hn
  have him : z.im ≠ 0 := fun h => hn ⟨z.re, Complex.ext rfl h.symm⟩
  have h0 : p ≠ 0 := fun h => hd (by simp [h])
  have hx : (p.map Complex.ofRealHom).eval z ≠ 0 :=
    fun h => hn (hs.mem_range_of_isRoot h0 h)
  have he : (p.map Complex.ofRealHom).eval z +
      (c : ℂ) * (p.map Complex.ofRealHom).derivative.eval z = 0 := by
    simpa only [IsRoot.def, perturb, Polynomial.map_add, Polynomial.map_mul, map_C,
      derivative_map, eval_add, eval_mul, eval_C, Complex.ofRealHom_eq_coe] using
      isRoot_of_mem_roots hz
  have hq : 1 + (c : ℂ) * ((p.map Complex.ofRealHom).derivative.eval z /
      (p.map Complex.ofRealHom).eval z) = 0 := by
    rw [← mul_div_assoc, eq_neg_of_add_eq_zero_right he, neg_div, div_self hx, add_neg_cancel]
  have hi := congrArg Complex.im hq
  simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_add, zero_mul, add_zero, Complex.zero_im] at hi
  have hs' := log_ratio_strict hs hd him hx
  rw [(mul_eq_zero.mp hi).resolve_left hc, zero_mul] at hs'
  exact lt_irrefl _ hs'

private theorem log_ratio_deriv_strict (hs : p.Splits) (hd : p.natDegree ≠ 0)
    {x : ℝ} (hx : p.eval x ≠ 0) :
    0 < (p.derivative.eval x)^2 - p.eval x * p.derivative.derivative.eval x := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with | ind n ih
  obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero
    (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)).ne'
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from ha)
  have hq : q.eval x ≠ 0 := fun h => hx (by rw [eval_mul, h, mul_zero])
  have hq0 : q ≠ 0 := fun h => hq (by rw [h, eval_zero])
  rw [natDegree_mul (X_sub_C_ne_zero a) hq0, natDegree_X_sub_C] at hn
  have hi : 0 ≤ (q.derivative.eval x)^2 - q.eval x * q.derivative.derivative.eval x := by
    by_cases he : q.natDegree = 0
    · simp [derivative_eq_zero.mpr he]
    exact (ih q.natDegree (by omega) (splits_X_sub_C_mul_iff.mp hs) he hq rfl).le
  simp only [derivative_mul, derivative_X_sub_C, one_mul, map_add, eval_add, eval_mul, eval_sub,
    eval_X, eval_C]
  convert add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hq)
    (mul_nonneg (sq_nonneg (x - a)) hi) using 1
  ring

theorem rootMultiplicity_perturb_of_root (hc : c ≠ 0) {x : ℝ} (hx : p.IsRoot x) :
    (perturb c p).rootMultiplicity x = p.rootMultiplicity x - 1 := by
  by_cases hp : p = 0
  · simp [hp, perturb]
  have hpos := (rootMultiplicity_pos hp).mpr hx
  have hd : p.natDegree ≠ 0 := by
    have h := (Multiset.count_le_card x p.roots).trans (card_roots' p)
    rw [count_roots] at h
    exact (hpos.trans_le h).ne'
  have hn : perturb c p ≠ 0 := fun he => hd (by rw [← natDegree_perturb c p, he, natDegree_zero])
  have h₁ := rootMultiplicity_add x (show p + C c * p.derivative ≠ 0 from hn)
  have he : perturb c p + -p = C c * p.derivative := by unfold perturb; ring
  have h₂ := rootMultiplicity_add x (show perturb c p + -p ≠ 0 by
    rw [he]
    exact mul_ne_zero (C_ne_zero.mpr hc) (derivative_ne_zero.mpr hd))
  have hneg : (-p).rootMultiplicity x = p.rootMultiplicity x := by
    rw [← count_roots, roots_neg, count_roots]
  rw [rootMultiplicity_C_mul hc, derivative_rootMultiplicity_of_root hx] at h₁
  rw [he, hneg, rootMultiplicity_C_mul hc, derivative_rootMultiplicity_of_root hx] at h₂
  unfold perturb at *
  omega

theorem rootMultiplicity_perturb_le (hc : c ≠ 0) (hs : p.Splits) (x : ℝ) :
    (perturb c p).rootMultiplicity x ≤ max 1 (p.rootMultiplicity x - 1) := by
  by_cases hx : p.IsRoot x
  · rw [rootMultiplicity_perturb_of_root hc hx]
    exact le_max_right _ _
  refine le_trans ?_ (le_max_left _ _)
  by_contra! h
  have hn := (rootMultiplicity_pos'.mp (lt_trans Nat.zero_lt_one h)).1
  obtain ⟨h₁, h₂⟩ := (one_lt_rootMultiplicity_iff_isRoot hn).mp h
  simp only [IsRoot.def, perturb, map_add, derivative_mul, derivative_C, zero_mul, zero_add,
    eval_add, eval_mul, eval_C] at h₁ h₂
  have hd : p.natDegree ≠ 0 := by
    intro hd
    apply hx
    simpa [derivative_eq_zero.mpr hd] using h₁
  have hp := log_ratio_deriv_strict hs hd (show p.eval x ≠ 0 from hx)
  nlinarith [congrArg (· * p.derivative.derivative.eval x) h₁,
    congrArg (· * p.derivative.eval x) h₂]

theorem simple_perturb (c : ℝ) (hs : p.Splits) (hn : p.roots.Nodup) :
    (perturb c p).roots.Nodup := by
  by_cases hc : c = 0
  · simpa [perturb, hc] using hn
  rw [Multiset.nodup_iff_count_le_one] at hn ⊢
  intro x
  have h := hn x
  rw [count_roots] at h ⊢
  exact (rootMultiplicity_perturb_le hc hs x).trans (by omega)

theorem splits_iterate_perturb (c : ℝ) (hs : p.Splits) (d : ℕ) :
    ((perturb c)^[d] p).Splits := by
  induction d with
  | zero => exact hs
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact splits_perturb c ih

theorem simple_iterate_perturb {d : ℕ} (hc : c ≠ 0) (hs : p.Splits) (hd : p.natDegree ≤ d) :
    ((perturb c)^[d] p).roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro x
  rw [count_roots]
  have h (n : ℕ) :
      ((perturb c)^[n] p).rootMultiplicity x ≤ max 1 (p.natDegree - n) := by
    induction n with
    | zero =>
      have hx := (Multiset.count_le_card x p.roots).trans (card_roots' p)
      rw [count_roots] at hx
      exact hx.trans (le_max_right _ _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (rootMultiplicity_perturb_le hc (splits_iterate_perturb c hs n) x).trans (by omega)
  exact (h d).trans (by omega)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
end
