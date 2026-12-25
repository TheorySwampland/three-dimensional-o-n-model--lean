module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta

/-! Coefficients of a polynomial without zeros in the open upper half-plane,
plateau/tilted.md (2). The first two coefficients bound the sum of the squares of
the reciprocal roots, and Newton's identities bound all others. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open Polynomial Finset

variable {n : ℕ} {ν : Fin n → ℂ}

/-- The elementary symmetric polynomials of the slopes. -/
def elementary (ν : Fin n → ℂ) (k : ℕ) : ℂ := MvPolynomial.aeval ν (MvPolynomial.esymm (Fin n) ℂ k)

theorem elementary_eq (ν : Fin n → ℂ) (k : ℕ) :
    elementary ν k = ∑ t ∈ powersetCard k univ, ∏ l ∈ t, ν l := by
  simp [elementary, MvPolynomial.esymm, map_sum, map_prod]

theorem coeff_prod (ν : Fin n → ℂ) (k : ℕ) :
    (∏ l, (1 + C (ν l) * X)).coeff k = elementary ν k := by
  rw [prod_one_add, finsetSum_coeff, elementary_eq]
  have h (t : Finset (Fin n)) : (∏ l ∈ t, C (ν l) * X).coeff k =
      if t.card = k then ∏ l ∈ t, ν l else 0 := by
    rw [prod_mul_distrib, prod_const, ← map_prod, coeff_C_mul, coeff_X_pow]
    simp [eq_comm]
  simp only [h]
  rw [← sum_filter, powersetCard_eq_filter]

theorem elementary_one (ν : Fin n → ℂ) : elementary ν 1 = ∑ l, ν l := by
  simp [elementary_eq, powersetCard_one]

theorem newton (ν : Fin n → ℂ) (k : ℕ) :
    (k : ℂ) * elementary ν k = (-1) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k,
      (-1) ^ a.1 * elementary ν a.1 * ∑ l, ν l ^ a.2 := by
  have h := congrArg (MvPolynomial.aeval ν) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℂ k)
  simpa [elementary, MvPolynomial.psum, map_sum] using h

/-- The square sum of slopes in the closed lower half-plane. -/
theorem square_sum (hν : ∀ l, (ν l).im ≤ 0) :
    ∑ l, ‖ν l‖ ^ 2 ≤ 3 * ‖elementary ν 1‖ ^ 2 + 2 * ‖elementary ν 2‖ := by
  have h1 : elementary ν 1 = ∑ l, ν l := elementary_one ν
  have h2 : ∑ l, ν l ^ 2 = elementary ν 1 ^ 2 - 2 * elementary ν 2 := by
    have h := newton ν 2
    have h0 : elementary ν 0 = 1 := by simp [elementary]
    rw [show (antidiagonal 2).filter (fun a : ℕ × ℕ => a.1 < 2) = {(0, 2), (1, 1)} by decide,
      sum_insert (by decide), sum_singleton] at h
    simp only [h0, pow_one, ← h1] at h
    push_cast at h
    linear_combination h
  have him : ∑ l, (ν l).im ^ 2 ≤ ‖elementary ν 1‖ ^ 2 := by
    have ha : ∑ l, (ν l).im ^ 2 ≤ (∑ l, (ν l).im) ^ 2 := by
      have := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun l => -(ν l).im)
        fun l _ => neg_nonneg.mpr (hν l)
      simpa [sum_neg_distrib] using this
    refine ha.trans ?_
    rw [← Complex.im_sum, ← h1, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have hre : ∑ l, ((ν l).re ^ 2 - (ν l).im ^ 2) ≤ ‖elementary ν 1‖ ^ 2 + 2 * ‖elementary ν 2‖ := by
    have : ∑ l, ((ν l).re ^ 2 - (ν l).im ^ 2) = (∑ l, ν l ^ 2).re := by
      rw [Complex.re_sum]
      exact sum_congr rfl fun l _ => by rw [sq, sq, sq, Complex.mul_re]
    rw [this, h2]
    refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans_eq ?_)
    rw [norm_pow, norm_mul, Complex.norm_ofNat]
  have hn (l : Fin n) : ‖ν l‖ ^ 2 = ((ν l).re ^ 2 - (ν l).im ^ 2) + 2 * (ν l).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [hn, sum_add_distrib, ← mul_sum]
  linarith

theorem elementary_le (hν : ∀ l, (ν l).im ≤ 0) (k : ℕ) :
    ‖elementary ν k‖ ≤ √(3 * ‖elementary ν 1‖ ^ 2 + 2 * ‖elementary ν 2‖) ^ k := by
  set S := √(3 * ‖elementary ν 1‖ ^ 2 + 2 * ‖elementary ν 2‖) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hsq : S ^ 2 = 3 * ‖elementary ν 1‖ ^ 2 + 2 * ‖elementary ν 2‖ := Real.sq_sqrt (by positivity)
  have hs := square_sum hν
  rw [← hsq] at hs
  have hl (l : Fin n) : ‖ν l‖ ≤ S := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hS0 two_ne_zero).mp (le_trans ?_ hs)
    exact single_le_sum (f := fun l => ‖ν l‖ ^ 2) (fun l _ => sq_nonneg _) (mem_univ l)
  have hp (m : ℕ) : ‖∑ l, ν l ^ (m + 1)‖ ≤ S ^ (m + 1) := by
    rcases m with _ | m
    · have h1 : elementary ν 1 = ∑ l, ν l := elementary_one ν
      simp only [zero_add, pow_one, ← h1]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) hS0 two_ne_zero).mp ?_
      rw [hsq]
      nlinarith [norm_nonneg (elementary ν 2), sq_nonneg ‖elementary ν 1‖]
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ l, ‖ν l ^ (m + 1 + 1)‖ ≤ ∑ l, S ^ m * ‖ν l‖ ^ 2 := sum_le_sum fun l _ => by
            rw [norm_pow, show m + 1 + 1 = m + 2 from rfl, pow_add]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hl l) m) (sq_nonneg _)
        _ ≤ S ^ m * S ^ 2 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hs (by positivity)
        _ = _ := by rw [← pow_add]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [elementary]
    have h := congrArg norm (newton ν k)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast] at h
    have hb : ‖∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 * elementary ν a.1 * ∑ l, ν l ^ a.2‖ ≤
        k * S ^ k := by
      refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => S ^ k) fun a ha => ?_).trans ?_)
      · obtain ⟨ha1, ha2⟩ := mem_filter.mp ha
        have ha' := mem_antidiagonal.mp ha1
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (n := a.2) (by omega)
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hm]
        refine (mul_le_mul (ih _ ha2) (hp m) (norm_nonneg _) (by positivity)).trans_eq ?_
        rw [← pow_add]; congr 1; omega
      · rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : ((antidiagonal k).filter fun a : ℕ × ℕ => a.1 < k) ⊆ (antidiagonal k).erase (k, 0) :=
          fun a ha => by
            obtain ⟨h1, h2⟩ := mem_filter.mp ha
            exact mem_erase.mpr ⟨fun h => by rw [h] at h2; exact lt_irrefl _ h2, h1⟩
        have h' := card_le_card this
        rw [card_erase_of_mem (by simp), Nat.card_antidiagonal, Nat.add_sub_cancel] at h'
        exact_mod_cast h'
    rw [← h] at hb
    exact le_of_mul_le_mul_left hb (Nat.cast_pos.mpr hk)

/-- A polynomial with nonzero value at the origin is a product of such factors. -/
theorem factor {q : ℂ[X]} (h0 : q.coeff 0 ≠ 0) (hq : ∀ t : ℂ, 0 < t.im → q.eval t ≠ 0) :
    ∃ (n : ℕ) (ν : Fin n → ℂ), (∀ l, (ν l).im ≤ 0) ∧ q = C (q.coeff 0) * ∏ l, (1 + C (ν l) * X) := by
  have hs := IsAlgClosed.splits q
  have hq0 : q ≠ 0 := fun h => h0 (by simp [h])
  let L := q.roots.toList
  have hroot (l : Fin L.length) : q.IsRoot (L.get l) :=
    isRoot_of_mem_roots (Multiset.mem_toList.mp (L.get_mem l))
  have hne (l : Fin L.length) : L.get l ≠ 0 := fun h => h0 (by
    have := hroot l; rwa [h, IsRoot.def, ← coeff_zero_eq_eval_zero] at this)
  refine ⟨L.length, fun l => -(L.get l)⁻¹, fun l => ?_, ?_⟩
  · have him : (L.get l).im ≤ 0 := not_lt.mp fun h => hq _ h (hroot l)
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_nonpos_of_nonpos_of_nonneg him (Complex.normSq_nonneg _)
  · have hp : q = C q.leadingCoeff * ∏ l : Fin L.length, (X - C (L.get l)) := by
      conv_lhs => rw [hs.eq_prod_roots]
      congr 1
      rw [← Multiset.coe_toList q.roots, Multiset.map_coe, Multiset.prod_coe]
      exact (Fin.prod_univ_fun_getElem L fun x => X - C x).symm
    have hf (l : Fin L.length) : X - C (L.get l) =
        C (-(L.get l)) * (1 + C (-(L.get l)⁻¹) * X) := by
      rw [mul_add, ← mul_assoc, ← C_mul, neg_mul_neg, mul_inv_cancel₀ (hne l)]
      simp; ring
    have hq' : q = C (q.leadingCoeff * ∏ l : Fin L.length, -(L.get l)) *
        ∏ l : Fin L.length, (1 + C (-(L.get l)⁻¹) * X) := by
      conv_lhs => rw [hp]
      simp only [hf]
      rw [prod_mul_distrib, C_mul, map_prod, mul_assoc]
    have hc : q.coeff 0 = q.leadingCoeff * ∏ l : Fin L.length, -(L.get l) := by
      conv_lhs => rw [hq']
      rw [coeff_C_mul, coeff_prod]
      simp [elementary]
    rw [hc]
    exact hq'

/-- All normalized coefficients are bounded by the first two. -/
theorem coeff_le {q : ℂ[X]} (h0 : q.coeff 0 ≠ 0) (hq : ∀ t : ℂ, 0 < t.im → q.eval t ≠ 0) (k : ℕ) :
    ‖q.coeff k / q.coeff 0‖ ≤
      √(3 * ‖q.coeff 1 / q.coeff 0‖ ^ 2 + 2 * ‖q.coeff 2 / q.coeff 0‖) ^ k := by
  obtain ⟨n, ν, hν, he⟩ := factor h0 hq
  have hc (m : ℕ) : q.coeff m / q.coeff 0 = elementary ν m := by
    conv_lhs => rw [he]
    rw [coeff_C_mul, coeff_C_mul, coeff_prod, coeff_prod, show elementary ν 0 = 1 by simp [elementary],
      mul_one, mul_div_cancel_left₀ _ h0]
  rw [hc, hc, hc]
  exact elementary_le hν k

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
