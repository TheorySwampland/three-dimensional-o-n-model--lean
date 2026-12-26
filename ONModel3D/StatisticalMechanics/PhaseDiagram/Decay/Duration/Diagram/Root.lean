module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Root

/-! The real-root estimate in nullcone/diagram.md (4). The coefficients are signed,
so the arithmetic-geometric mean inequality is applied to the squares of the reciprocals
of the roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Polynomial

/-- The negative second derivative at zero of the logarithm of a normalized polynomial. -/
def spread (p : ℝ[X]) : ℝ := (p.coeff 1 / p.coeff 0) ^ 2 - 2 * (p.coeff 2 / p.coeff 0)

theorem spread_factor {p : ℝ[X]} (h0 : p.coeff 0 ≠ 0) {a : ℝ} (ha : a ≠ 0) :
    spread ((X - C a) * p) = (a⁻¹) ^ 2 + spread p := by
  rw [spread, spread, sub_mul]
  simp only [coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero, zero_sub]
  field_simp
  ring

/-- The same multiset records the square sum and the square of the top coefficient. -/
theorem reciprocal_squares {p : ℝ[X]} (hs : p.Splits) (h0 : p.coeff 0 ≠ 0) :
    ∃ T : Multiset ℝ, T.card = p.natDegree ∧ (∀ b ∈ T, 0 < b) ∧
      T.sum = spread p ∧ T.prod = (p.leadingCoeff / p.coeff 0) ^ 2 := by
  induction hd : p.natDegree generalizing p with
  | zero =>
    have h1 := coeff_eq_zero_of_natDegree_lt (p := p) (by omega : p.natDegree < 1)
    have h2 := coeff_eq_zero_of_natDegree_lt (p := p) (by omega : p.natDegree < 2)
    exact ⟨0, by simp [spread, h1, h2, leadingCoeff, hd, h0]⟩
  | succ n ih =>
    have hp : p ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
    obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero (by rw [degree_eq_natDegree hp, hd]; exact_mod_cast Nat.succ_ne_zero n)
    obtain ⟨q, hq⟩ := (dvd_iff_isRoot (p := p) (a := a)).mpr ha
    have hq' : q ≠ 0 := fun h => hp (by rw [hq, h, mul_zero])
    have hs' := hs.of_dvd hp (show q ∣ p from hq ▸ dvd_mul_left _ _)
    rw [hq, natDegree_mul (X_sub_C_ne_zero _) hq', natDegree_X_sub_C] at hd
    have h1 : p.coeff 0 = -(a * q.coeff 0) := by
      rw [hq, sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul_zero, zero_sub]
    rw [h1, neg_ne_zero, mul_ne_zero_iff] at h0
    obtain ⟨T, hT, ht, hsum, hprod⟩ := ih hs' h0.2 (by omega)
    refine ⟨(a⁻¹ ^ 2) ::ₘ T, ?_, ?_, ?_, ?_⟩
    · rw [Multiset.card_cons, hT]
    · exact Multiset.forall_mem_cons.mpr ⟨sq_pos_of_ne_zero (inv_ne_zero h0.1), ht⟩
    · rw [Multiset.sum_cons, hsum, hq, spread_factor h0.2 h0.1]
    · rw [Multiset.prod_cons, hprod, h1, hq, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul]
      simp only [div_eq_mul_inv, inv_neg, mul_inv]
      ring

/-- Real-rooted leading coefficient estimate. Stating it with a majorant `K` for the
root mean square avoids fractional powers in the later estimates. -/
theorem coeff_cap {p : ℝ[X]} {n : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (h0 : p.coeff 0 ≠ 0) (hn : 1 ≤ n) (hd : p.natDegree ≤ n)
    (hs : ∀ z : ℂ, 0 < z.im → aeval z p ≠ 0) (hc : spread p ≤ n * K ^ 2) :
    |p.coeff n| ≤ |p.coeff 0| * K ^ n := by
  rcases hd.lt_or_eq with hlt | he
  · rw [coeff_eq_zero_of_natDegree_lt hlt, abs_zero]
    positivity
  have hp : p ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
  have hsp : p.Splits := by
    refine (LeeYang.splits_iff_complex_roots hp).mpr fun z hz => ?_
    by_contra hi
    rcases lt_or_gt_of_ne hi with h1 | h1
    · refine hs ((starRingEnd ℂ) z) (by simpa using h1) ?_
      rw [aeval_conj, hz, map_zero]
    · exact hs z h1 hz
  obtain ⟨T, hT, ht, hsum, hprod⟩ := reciprocal_squares hsp h0
  have hcard := hT.trans he
  have h1 := Graph.prod_le_mean ht (by omega)
  rw [hcard, hprod, hsum] at h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : 0 ≤ spread p := hsum ▸ Multiset.sum_nonneg (fun b hb => (ht b hb).le)
  have h3 := pow_le_pow_left₀ (div_nonneg h2 hn'.le) ((div_le_iff₀' hn').mpr hc) n
  rw [← pow_mul, mul_comm 2, pow_mul] at h3
  rw [← div_le_iff₀' (abs_pos.mpr h0), ← abs_div]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, show p.coeff n = p.leadingCoeff by rw [leadingCoeff, he]]
  exact h1.trans h3

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
