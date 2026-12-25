module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Level
import Mathlib.Tactic.GCongr

/-! One site of the ordered coupling. When the common level moves a point by a large
factor, one of the two weights has concentrated against its almost flat reference
weight, and the level is at most a small multiple of the entropy,
critical-state/work/moderate.md, section seven, item 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling

open Finset

variable {M : ℕ}

/-- A factor above which every move is paid by entropy. -/
def root (R δ : ℝ) : ℝ := 4 * R * Real.exp (1 + 1 / δ)

section Flat

variable {m : Fin M → ℝ} {R : ℝ} (hm : ∀ i, 0 < m i) (hR : ∀ i j, m i ≤ R * m j)
include hR

theorem partialSum_lower {k : ℕ} (hk : k ≤ M) : k * ∑ j, m j ≤ R * M * partialSum m k := by
  rw [← partialSum_one hk, partialSum, partialSum, sum_mul_sum, mul_assoc, ← mul_assoc, mul_sum]
  refine sum_le_sum fun i _ => ?_
  calc
    ∑ j, 1 * m j ≤ ∑ _j : Fin M, R * m i := sum_le_sum fun j _ => by rw [one_mul]; exact hR j i
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem partialSum_upper {k : ℕ} (hk : k ≤ M) : M * partialSum m k ≤ R * k * ∑ j, m j := by
  rw [mul_assoc, ← partialSum_one hk, partialSum, partialSum, sum_mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  calc
    M * m i = ∑ _j : Fin M, m i := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ j, R * m j := sum_le_sum fun j _ => hR i j
    _ = _ := by simp only [one_mul, mul_sum]

end Flat

theorem level_le {p q m n : Fin M → ℝ} {R δ : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1)
    (hmR : ∀ i j, m i ≤ R * m j) (hnR : ∀ i j, n i ≤ R * n j)
    {i j : Fin M} (hij : root R δ ^ 2 * (i.val + 1) < j.val + 1) {t : ℝ} (ht : 0 < t)
    (hi : t ≤ partialSum p (i.val + 1)) (hj : partialSum q j.val < t) :
    t ≤ δ * (entropy p m + entropy q n) := by
  classical
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hδ' : 0 < 1 / δ := one_div_pos.mpr hδ
  have hexp : 2 + 1 / δ ≤ Real.exp (1 + 1 / δ) := by
    have := Real.add_one_le_exp (1 + 1 / δ)
    linarith
  set κ := root R δ with hκd
  have hκ4 : κ / (4 * R) = Real.exp (1 + 1 / δ) := by
    rw [hκd, root, mul_div_cancel_left₀ _ (by positivity)]
  have hκR : 4 * R * 2 ≤ κ := by
    rw [hκd, root]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hκ : 0 < κ := by linarith
  have hM : 0 < (M : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt i.isLt
  have he1 : 0 ≤ entropy p m := entropy_nonneg_one hp hm hp1
  have he2 : 0 ≤ entropy q n := entropy_nonneg_one hq hn hq1
  have key {e : ℝ} (he : t * (1 / δ) ≤ e) : t ≤ δ * e := by
    rw [mul_one_div, div_le_iff₀ hδ] at he
    linarith
  rcases lt_or_ge ((i.val + 1 : ℝ) * κ) (t * M) with hA | hB
  · have hT : 0 < ∑ x, m x := sum_pos (fun x _ => hm x) ⟨i, mem_univ i⟩
    have hs := entropy_set hp hm hp1 (univ.filter fun x : Fin M => x.val < i.val + 1)
      (div_pos hκ hR0)
    change partialSum p (i.val + 1) * _ + _ * (partialSum m (i.val + 1) / _) ≤ _ at hs
    have hβ : κ / R * (partialSum m (i.val + 1) / ∑ x, m x) ≤ t := by
      have hu := partialSum_upper (hR := hmR) (k := i.val + 1) i.isLt
      rw [div_mul_div_comm, div_le_iff₀ (mul_pos hR0 hT)]
      refine le_of_mul_le_mul_left ?_ hM
      calc
        _ = κ * (M * partialSum m (i.val + 1)) := by ring
        _ ≤ κ * (R * ((i.val + 1 : ℕ) : ℝ) * ∑ x, m x) := mul_le_mul_of_nonneg_left hu hκ.le
        _ = ((i.val + 1 : ℝ) * κ) * (R * ∑ x, m x) := by push_cast; ring
        _ ≤ (t * M) * (R * ∑ x, m x) := mul_le_mul_of_nonneg_right hA.le (by positivity)
        _ = _ := by ring
    have hβ0 : 0 ≤ partialSum m (i.val + 1) / ∑ x, m x :=
      div_nonneg (sum_nonneg fun x _ => (hm x).le) hT.le
    have hlog : 1 + 1 / δ ≤ Real.log (κ / R) := by
      rw [Real.le_log_iff_exp_le (div_pos hκ hR0), le_div_iff₀ hR0, hκd, root]
      nlinarith [Real.exp_pos (1 + 1 / δ)]
    have h1 : t * (1 + 1 / δ) ≤ partialSum p (i.val + 1) * Real.log (κ / R) :=
      mul_le_mul hi hlog (by positivity) (ht.le.trans hi)
    refine (key ?_).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he2) hδ.le)
    linarith
  · have hT : 0 < ∑ x, n x := sum_pos (fun x _ => hn x) ⟨i, mem_univ i⟩
    have hs := entropy_set hq hn hq1 (univ.filter fun x : Fin M => x.val < j.val) one_half_pos
    change partialSum q j.val * _ + _ * (partialSum n j.val / _) ≤ _ at hs
    have hj1 : κ * (t * M) < j.val + 1 := by
      calc
        _ ≤ κ * ((i.val + 1 : ℝ) * κ) := mul_le_mul_of_nonneg_left hB hκ.le
        _ = κ ^ 2 * (i.val + 1) := by ring
        _ < _ := hij
    have hj0 : (1 : ℝ) ≤ j.val := by
      have h2 : (1 : ℝ) < j.val + 1 := by
        refine lt_of_le_of_lt ?_ hij
        have h3 : (1:ℝ) ≤ κ := by linarith
        have h4 : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
        nlinarith [one_le_pow₀ h3 (n := 2)]
      have h3 : 0 < j.val := by
        by_contra h
        rw [Nat.eq_zero_of_not_pos h] at h2
        simp at h2
      exact_mod_cast h3
    have hβ : t * Real.exp (1 + 1 / δ) ≤ (1 - 1 / 2) * (partialSum n j.val / ∑ x, n x) := by
      have hl := partialSum_lower (hR := hnR) (k := j.val) j.isLt.le
      rw [← hκ4, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) hT]
      refine le_of_mul_le_mul_left ?_ hM
      calc
        _ = κ * (t * M) * ∑ x, n x := by ring
        _ ≤ (j.val + 1) * ∑ x, n x := mul_le_mul_of_nonneg_right hj1.le hT.le
        _ ≤ 2 * (j.val * ∑ x, n x) := by nlinarith
        _ ≤ 2 * (R * M * partialSum n j.val) := by linarith
        _ = _ := by ring
    have hlog : -1 ≤ Real.log (1 / 2) := by
      rw [Real.le_log_iff_exp_le one_half_pos, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) one_half_pos]
      have := Real.add_one_le_exp (1 : ℝ)
      norm_num
      linarith
    have hq0 : 0 ≤ partialSum q j.val := sum_nonneg fun x _ => (hq x).le
    have h1 : -t ≤ partialSum q j.val * Real.log (1 / 2) := by nlinarith
    have h2 : t * (2 + 1 / δ) ≤ t * Real.exp (1 + 1 / δ) := mul_le_mul_of_nonneg_left hexp ht.le
    refine (key ?_).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left he1) hδ.le)
    linarith

/-- Two weights with ordered likelihood ratio on one site. -/
theorem compare_site {p q m n : Fin M → ℝ} {R δ L : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R) (hL : 0 ≤ L)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    (hr : ∀ i j, i ≤ j → p j * q i ≤ p i * q j)
    (hmR : ∀ i j, m i ≤ R * m j) (hnR : ∀ i j, n i ≤ R * n j) {Φ Ψ : Fin M → ℝ}
    (h : ∀ i j : Fin M, i ≤ j → Ψ j ≤ Φ i +
      if root R δ ^ 2 * (i.val + 1) < (j.val + 1 : ℝ) then L else 0) :
    (∑ i, p i) * ∑ j, q j * Ψ j ≤ (∑ i, q i) * ∑ i, p i * Φ i +
      L * δ * ((∑ i, q i) * entropy p m + (∑ i, p i) * entropy q n) := by
  classical
  rcases isEmpty_or_nonempty (Fin M) with hE | hE
  · simp [entropy]
  have hP : 0 < ∑ i, p i := sum_pos (fun x _ => hp x) univ_nonempty
  have hQ : 0 < ∑ i, q i := sum_pos (fun x _ => hq x) univ_nonempty
  set P := ∑ i, p i
  set Q := ∑ i, q i
  have hp' (i) : 0 < P⁻¹ * p i := mul_pos (inv_pos.mpr hP) (hp i)
  have hq' (i) : 0 < Q⁻¹ * q i := mul_pos (inv_pos.mpr hQ) (hq i)
  have hp1 : ∑ i, P⁻¹ * p i = 1 := by rw [← mul_sum, inv_mul_cancel₀ hP.ne']
  have hq1 : ∑ i, Q⁻¹ * q i = 1 := by rw [← mul_sum, inv_mul_cancel₀ hQ.ne']
  have he1 := entropy_nonneg_one hp' hm hp1
  have he2 := entropy_nonneg_one hq' hn hq1
  have hs1 : entropy (fun i => P⁻¹ * p i) m = P⁻¹ * entropy p m := by
    simpa using entropy_scale p m (inv_pos.mpr hP) one_pos hp hm
  have hs2 : entropy (fun i => Q⁻¹ * q i) n = Q⁻¹ * entropy q n := by
    simpa using entropy_scale q n (inv_pos.mpr hQ) one_pos hq hn
  have hc := compare_level (c := δ * (entropy (fun i => P⁻¹ * p i) m +
      entropy (fun i => Q⁻¹ * q i) n)) hp' hq' hp1 hq1 (fun i j hij => by
      have := mul_le_mul_of_nonneg_left (hr i j hij)
        (mul_nonneg (inv_pos.mpr hP).le (inv_pos.mpr hQ).le)
      linarith) hL (mul_nonneg hδ.le (add_nonneg he1 he2)) h
    fun i j t hB _ hi2 hj1 _ ht =>
      level_le hδ hR hp' hq' hm hn hp1 hq1 hmR hnR hB ht hi2 hj1
  rw [hs1, hs2] at hc
  simp only [mul_assoc, ← mul_sum] at hc
  have hf := mul_le_mul_of_nonneg_left hc (mul_nonneg hP.le hQ.le)
  have e1 : P * Q * (Q⁻¹ * ∑ i, q i * Ψ i) = P * ∑ i, q i * Ψ i := by field_simp
  have e2 : P * Q * (P⁻¹ * ∑ i, p i * Φ i +
      L * (δ * (P⁻¹ * entropy p m + Q⁻¹ * entropy q n))) =
      Q * ∑ i, p i * Φ i + L * δ * (Q * entropy p m + P * entropy q n) := by field_simp
  rwa [e1, e2] at hf

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling
end
