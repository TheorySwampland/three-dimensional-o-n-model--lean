module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row.Angle
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev

/-! Coefficient inequalities for a stable pair of polynomials with nonnegative
coefficients, in place of the determinants of replica/coefficient.md. The quotient `N / M`
is a nonnegative constant plus simple poles on the negative axis with nonnegative
residues, and the first three Taylor coefficients at zero are compared by Cauchy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row

open Polynomial
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole (blade mul_blade local_sum divides)

variable {M N : ℝ[X]}

theorem splits_of_upper (hs : ∀ t : ℂ, 0 < t.im → aeval t M ≠ 0) : M.Splits := by
  by_cases h0 : M = 0
  · exact h0 ▸ Splits.zero
  refine (LeeYang.splits_iff_complex_roots h0).mpr fun z hz => ?_
  by_contra hi
  rcases lt_or_gt_of_ne hi with h1 | h1
  · refine hs ((starRingEnd ℂ) z) (by simpa using h1) ?_
    rw [aeval_conj, hz, map_zero]
  · exact hs z h1 hz

theorem root_neg (hn : ∀ n, 0 ≤ M.coeff n) (h0 : 0 < M.coeff 0) {a : ℝ} (ha : M.IsRoot a) :
    a < 0 := by
  by_contra h1
  have h2 : M.coeff 0 ≤ M.eval a := by
    rw [eval_eq_sum_range]
    exact (le_of_eq (by simp)).trans (Finset.single_le_sum (f := fun n => M.coeff n * a ^ n)
      (fun n _ => mul_nonneg (hn n) (pow_nonneg (not_lt.mp h1) n))
      (Finset.mem_range.mpr (Nat.succ_pos M.natDegree)))
  rw [ha] at h2
  exact h2.not_gt h0

/-- The partial fractions of a stable pair. -/
theorem Stable.fractions (h : Stable M N) (hs : ∀ t : ℂ, 0 < t.im → aeval t M ≠ 0)
    (hM : M ≠ 0) (hn : ∀ n, 0 ≤ M.coeff n) (hN : ∀ n, 0 ≤ N.coeff n) :
    ∃ (c : ℝ) (d : ℝ → ℝ), 0 ≤ c ∧ (∀ a, M.IsRoot a → 0 ≤ d a) ∧
      N = C c * M + ∑ a ∈ M.roots.toFinset, C (d a) * blade M a := by
  classical
  have hlead (p : ℝ[X]) (hp : ∀ n, 0 ≤ p.coeff n) (h : p ≠ 0) : 0 < p.leadingCoeff :=
    (hp _).lt_of_ne' (leadingCoeff_ne_zero.mpr h)
  have hdeg : N.natDegree ≤ M.natDegree := by
    by_cases h0 : N = 0
    · simp [h0]
    · exact h.degree (hlead M hn hM) (hlead N hN h0)
  choose! d hd he using fun a (_ : M.IsRoot a) => h.local hM a
  let S := ∑ a ∈ M.roots.toFinset, C (d a) * blade M a
  obtain ⟨q, hq⟩ : M ∣ N - S := divides (splits_of_upper hs) hM (local_sum hM he)
  have hblade {a : ℝ} (ha : a ∈ M.roots.toFinset) : (blade M a).natDegree < M.natDegree := by
    have hr := isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha)
    have h1 : blade M a ≠ 0 := fun h => hM (by rw [← mul_blade hr, h, mul_zero])
    conv_rhs => rw [← mul_blade hr, natDegree_mul (X_sub_C_ne_zero a) h1, natDegree_X_sub_C]
    omega
  have hSd : S.natDegree ≤ M.natDegree := natDegree_sum_le_of_forall_le _ _ fun a ha =>
    (natDegree_C_mul_le _ _).trans (hblade ha).le
  have hq0 : q.natDegree = 0 := by
    by_cases h0 : q = 0
    · simp [h0]
    have h1 := congrArg natDegree hq
    rw [natDegree_mul hM h0] at h1
    have := (natDegree_sub_le N S).trans (max_le hdeg hSd)
    omega
  have hqc := eq_C_of_natDegree_eq_zero hq0
  refine ⟨q.coeff 0, d, ?_, hd, ?_⟩
  · have h1 := congrArg (fun p : ℝ[X] => p.coeff M.natDegree) hq
    have h2 : S.coeff M.natDegree = 0 := by
      simp only [S, finsetSum_coeff, coeff_C_mul]
      exact Finset.sum_eq_zero fun a ha => by
        rw [coeff_eq_zero_of_natDegree_lt (hblade ha), mul_zero]
    rw [coeff_sub, h2, sub_zero, hqc, mul_comm, coeff_C_mul] at h1
    exact nonneg_of_mul_nonneg_left (h1 ▸ hN _) (hlead M hn hM)
  · rw [← hqc]
    change N = q * M + S
    linear_combination hq

/-- The first three coefficients of a stable pair. -/
theorem Stable.coefficients (h : Stable M N) (hs : ∀ t : ℂ, 0 < t.im → aeval t M ≠ 0)
    (hn : ∀ n, 0 ≤ M.coeff n) (h0 : 0 < M.coeff 0) (hN : ∀ n, 0 ≤ N.coeff n) :
    ∃ G G2 G3 : ℝ, 0 ≤ G ∧ 0 ≤ G2 ∧ G2 ^ 2 ≤ G * G3 ∧ N.coeff 0 = M.coeff 0 * G ∧
      N.coeff 1 = M.coeff 1 * G - M.coeff 0 * G2 ∧
      N.coeff 2 = M.coeff 2 * G - M.coeff 1 * G2 + M.coeff 0 * G3 := by
  have hM : M ≠ 0 := fun h => by simp [h] at h0
  obtain ⟨c, d, hc, hd, he⟩ := h.fractions hs hM hn hN
  let T := M.roots.toFinset
  have hT {a : ℝ} (ha : a ∈ T) : M.IsRoot a := isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha)
  let r (a : ℝ) := (-a)⁻¹
  have hr {a : ℝ} (ha : a ∈ T) : 0 < r a := inv_pos.mpr (neg_pos.mpr (root_neg hn h0 (hT ha)))
  have hb {a : ℝ} (ha : a ∈ T) : (blade M a).coeff 0 = M.coeff 0 * r a ∧
      (blade M a).coeff 1 = M.coeff 1 * r a - M.coeff 0 * r a ^ 2 ∧
      (blade M a).coeff 2 = M.coeff 2 * r a - M.coeff 1 * r a ^ 2 + M.coeff 0 * r a ^ 3 := by
    have ha0 : -a * r a = 1 := mul_inv_cancel₀ (neg_pos.mpr (root_neg hn h0 (hT ha))).ne'
    have hm := mul_blade (hT ha)
    have e0 : M.coeff 0 = -a * (blade M a).coeff 0 := by
      conv_lhs => rw [← hm]
      rw [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul_zero]
      ring
    have e1 : M.coeff 1 = (blade M a).coeff 0 - a * (blade M a).coeff 1 := by
      conv_lhs => rw [← hm]
      rw [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul]
    have e2 : M.coeff 2 = (blade M a).coeff 1 - a * (blade M a).coeff 2 := by
      conv_lhs => rw [← hm]
      rw [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul]
    have f0 : (blade M a).coeff 0 = M.coeff 0 * r a := by
      rw [e0]; linear_combination -(blade M a).coeff 0 * ha0
    have f1 : (blade M a).coeff 1 = M.coeff 1 * r a - M.coeff 0 * r a ^ 2 := by
      linear_combination -(blade M a).coeff 1 * ha0 - r a * e1 - r a * f0
    refine ⟨f0, f1, ?_⟩
    linear_combination -(blade M a).coeff 2 * ha0 - r a * e2 - r a * f1
  have hdT {a : ℝ} (ha : a ∈ T) : 0 ≤ d a := hd a (hT ha)
  have hco (m : ℕ) : N.coeff m = c * M.coeff m + ∑ a ∈ T, d a * (blade M a).coeff m := by
    conv_lhs => rw [he]
    simp only [coeff_add, coeff_C_mul, finsetSum_coeff, T]
  refine ⟨c + ∑ a ∈ T, d a * r a, ∑ a ∈ T, d a * r a ^ 2, ∑ a ∈ T, d a * r a ^ 3, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact add_nonneg hc (Finset.sum_nonneg fun a ha => mul_nonneg (hdT ha) (hr ha).le)
  · exact Finset.sum_nonneg fun a ha => mul_nonneg (hdT ha) (sq_nonneg _)
  · have h3 : 0 ≤ ∑ a ∈ T, d a * r a ^ 3 :=
      Finset.sum_nonneg fun a ha => mul_nonneg (hdT ha) (pow_pos (hr ha) 3).le
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul T (f := fun a => d a * r a)
      (g := fun a => d a * r a ^ 3) (r := fun a => d a * r a ^ 2)
      (fun a ha => mul_nonneg (hdT ha) (hr ha).le)
      (fun a ha => mul_nonneg (hdT ha) (pow_pos (hr ha) 3).le) fun a _ => le_of_eq (by ring)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) h3
  · rw [hco, Finset.sum_congr rfl fun a ha => by rw [(hb ha).1], mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun a _ => by ring)
  · rw [hco, Finset.sum_congr rfl fun a ha => by rw [(hb ha).2.1], mul_add, Finset.mul_sum,
      Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
    exact congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun a _ => by ring)
  · rw [hco, Finset.sum_congr rfl fun a ha => by rw [(hb ha).2.2], mul_add, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, add_sub_assoc, add_assoc, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun a _ => by ring)

/-- The first logarithmic derivative decreases, and the squared decrease is paid by the
decrease of the logarithmic curvature. -/
theorem Stable.step (h : Stable M N) (hs : ∀ t : ℂ, 0 < t.im → aeval t M ≠ 0)
    (hn : ∀ n, 0 ≤ M.coeff n) (h0 : 0 < M.coeff 0) (hN : ∀ n, 0 ≤ N.coeff n) :
    M.coeff 0 * N.coeff 1 ≤ M.coeff 1 * N.coeff 0 ∧ (0 < N.coeff 0 →
      (M.coeff 1 / M.coeff 0 - N.coeff 1 / N.coeff 0) ^ 2 ≤
        ((M.coeff 1 / M.coeff 0) ^ 2 - 2 * M.coeff 2 / M.coeff 0) -
          ((N.coeff 1 / N.coeff 0) ^ 2 - 2 * N.coeff 2 / N.coeff 0)) := by
  obtain ⟨G, G2, G3, _, h2, h3, e0, e1, e2⟩ := h.coefficients hs hn h0 hN
  refine ⟨?_, fun hp => ?_⟩
  · rw [e0, e1]
    nlinarith [mul_nonneg (mul_pos h0 h0).le h2]
  have hG : 0 < G := pos_of_mul_pos_right (e0 ▸ hp) h0.le
  have f1 : N.coeff 1 / N.coeff 0 = M.coeff 1 / M.coeff 0 - G2 / G := by
    rw [e0, e1]; field_simp
  have f2 : 2 * N.coeff 2 / N.coeff 0 = 2 * M.coeff 2 / M.coeff 0 -
      2 * (M.coeff 1 / M.coeff 0) * (G2 / G) + 2 * (G3 / G) := by
    rw [e0, e2]; field_simp
  have h4 : (G2 / G) ^ 2 ≤ G3 / G := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hG 2) hG]
    nlinarith
  rw [f1, f2]
  nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row
end
