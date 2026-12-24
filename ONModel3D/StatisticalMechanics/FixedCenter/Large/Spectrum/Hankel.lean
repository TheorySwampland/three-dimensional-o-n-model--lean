module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Root
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A reflection positive even sequence on a cycle of even length has a
cosine transform which decreases with the distance of the frequency from
zero, infrared/decay.md, lines 117–135. The finite certificate is a sum of
two squares of polynomials, so no spectral representation is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Polynomial

/-- The linear functional on polynomials with the given moments. -/
def moment (c : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ := lsum fun n => c n • LinearMap.id

theorem moment_term (c : ℕ → ℝ) (a : ℝ) (n : ℕ) : moment c (C a * X^n) = a * c n := by
  rw [moment, lsum_apply, C_mul_X_pow_eq_monomial]
  exact (sum_monomial_index a _ (map_zero (c n • LinearMap.id))).trans (mul_comm _ _)

/-- Positivity across a plane between two sites. -/
def Hankel (m : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ w : ℕ → ℝ, 0 ≤ ∑ a ∈ Finset.range (m+1), ∑ b ∈ Finset.range (m+1), w a * w b * c (a+b+1)

theorem Hankel.moment_nonneg {m : ℕ} {c : ℕ → ℝ} (hc : Hankel m c) {A : ℝ[X]}
    (hA : A.natDegree ≤ m) : 0 ≤ moment c (X * A^2) := by
  have he := A.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hA)
  have hs : X * A^2 = ∑ a ∈ Finset.range (m+1), ∑ b ∈ Finset.range (m+1),
      C (A.coeff a * A.coeff b) * X^(a+b+1) := by
    conv_lhs => rw [he, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [C_mul]
    ring
  rw [hs]
  simp only [map_sum, moment_term]
  exact hc A.coeff

/-- A sum of two squares of polynomials of bounded degree. -/
def TwoSquare (m : ℕ) (Q : ℝ[X]) : Prop :=
  ∃ A B : ℝ[X], A.natDegree ≤ m ∧ B.natDegree ≤ m ∧ Q = A^2 + B^2

theorem TwoSquare.mul_quad {n m k : ℕ} {Q : ℝ[X]} (h : TwoSquare n Q) :
    TwoSquare (n+1) (Q * quad m k) := by
  obtain ⟨A,B,ha,hb,rfl⟩ := h
  let L : ℝ[X] := X - C (Real.cos (freq m k))
  let s : ℝ[X] := C (Real.sin (freq m k))
  have hl : L.natDegree ≤ 1 := natDegree_X_sub_C_le _
  have hs : s.natDegree ≤ 1 := (natDegree_C _).trans_le zero_le_one
  refine ⟨A*L - B*s, A*s + B*L, ?_, ?_, ?_⟩
  · exact (natDegree_sub_le_of_le (natDegree_mul_le_of_le ha hl)
      (natDegree_mul_le_of_le hb hs)).trans_eq (max_self _)
  · exact natDegree_add_le_of_degree_le (natDegree_mul_le_of_le ha hs)
      (natDegree_mul_le_of_le hb hl)
  · rw [quad_eq]
    change (A^2+B^2) * (L^2 + s^2) = _
    ring

theorem TwoSquare.prod {n m : ℕ} {Q : ℝ[X]} (h : TwoSquare n Q) (s : Finset ℕ) :
    TwoSquare (n + s.card) (Q * ∏ k ∈ s, quad m (k+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert a s ha ih =>
      have h' := ih.mul_quad (m := m) (k := a+1)
      rwa [mul_assoc, mul_comm (∏ k ∈ s, quad m (k+1)),
        ← Finset.prod_insert (f := fun k => quad m (k+1)) ha,
        add_assoc, ← Finset.card_insert_of_notMem ha] at h'

theorem TwoSquare.nonneg {n m : ℕ} {Q : ℝ[X]} {c : ℕ → ℝ} (h : TwoSquare n Q) (hn : n ≤ m)
    (hc : Hankel m c) : 0 ≤ moment c (X * Q) := by
  obtain ⟨A,B,ha,hb,rfl⟩ := h
  rw [mul_add, map_add]
  exact add_nonneg (hc.moment_nonneg (ha.trans hn)) (hc.moment_nonneg (hb.trans hn))

theorem quad_ne_zero (m k : ℕ) : quad m k ≠ 0 := fun h => by
  have h' := congrArg (fun P : ℝ[X] => P.coeff 2) h
  simp [quad, coeff_one] at h'

theorem quad_zero (m : ℕ) : quad m 0 = (1 - X)^2 := by
  have h : (C (2 * Real.cos (freq m 0)) : ℝ[X]) = 2 := by
    rw [freq, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one]
    rfl
  rw [quad, h]
  ring

theorem quad_half (m : ℕ) : quad m (m+1) = (1 + X)^2 := by
  have hf : freq m (m+1) = Real.pi := by
    have hm : (m : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    unfold freq len
    push_cast
    field_simp
  have h : (C (2 * Real.cos (freq m (m+1))) : ℝ[X]) = -2 := by
    rw [hf, Real.cos_pi, mul_neg, mul_one, C_neg]
    rfl
  rw [quad, h]
  ring

theorem quad_sub (m k l : ℕ) : quad m k - quad m l =
    C (2 * (Real.cos (freq m l) - Real.cos (freq m k))) * X := by
  simp only [quad, C_mul, C_sub]
  ring

theorem difference (m k l : ℕ) :
    (wavePoly m l - wavePoly m k) * (quad m k * quad m l) =
      C (2 * (Real.cos (freq m l) - Real.cos (freq m k))) * X *
        ((X^2 - 1)^2 * ∏ j ∈ Finset.range m, quad m (j+1)) := by
  have h := pow_sub_one_eq m
  linear_combination quad m k * wavePoly_mul m l - quad m l * wavePoly_mul m k +
    (1 - X^(len m)) * (1 - X^2) * quad_sub m k l +
    C (2 * (Real.cos (freq m l) - Real.cos (freq m k))) * X * (X^2 - 1) * h

theorem difference_zero {m k : ℕ} (hk : k < m) :
    wavePoly m 0 - wavePoly m (k+1) =
      C (2 * (Real.cos (freq m 0) - Real.cos (freq m (k+1)))) *
        (X * ((1 + X)^2 * ∏ j ∈ (Finset.range m).erase k, quad m (j+1))) := by
  apply mul_right_cancel₀ (mul_ne_zero (quad_ne_zero m (k+1)) (quad_ne_zero m 0))
  rw [difference, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hk), quad_zero]
  ring

theorem difference_half (m : ℕ) :
    wavePoly m 0 - wavePoly m (m+1) =
      C (2 * (Real.cos (freq m 0) - Real.cos (freq m (m+1)))) *
        (X * (1 * ∏ j ∈ Finset.range m, quad m (j+1))) := by
  apply mul_right_cancel₀ (mul_ne_zero (quad_ne_zero m (m+1)) (quad_ne_zero m 0))
  rw [difference, quad_zero, quad_half]
  ring

theorem difference_pair {m k l : ℕ} (hk : k < m) (hl : l < m) (h : l ≠ k) :
    wavePoly m (l+1) - wavePoly m (k+1) =
      C (2 * (Real.cos (freq m (l+1)) - Real.cos (freq m (k+1)))) *
        (X * ((X^2-1)^2 * ∏ j ∈ ((Finset.range m).erase k).erase l, quad m (j+1))) := by
  apply mul_right_cancel₀ (mul_ne_zero (quad_ne_zero m (k+1)) (quad_ne_zero m (l+1)))
  rw [difference, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hk),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h, Finset.mem_range.mpr hl⟩)]
  ring

theorem cos_freq_antitone {m l k : ℕ} (hl : l ≤ k) (hk : k ≤ m+1) :
    Real.cos (freq m k) ≤ Real.cos (freq m l) := by
  have hp := Real.pi_pos
  have hm : (0:ℝ) < len m := Nat.cast_pos.mpr (len_pos m)
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · unfold freq
    positivity
  · have hc : (k : ℝ) ≤ m + 1 := by exact_mod_cast hk
    have he : (len m : ℝ) = 2 * (m + 1) := by unfold len; push_cast; ring
    unfold freq
    rw [div_le_iff₀ hm, he]
    nlinarith
  · unfold freq
    have hc : (l : ℝ) ≤ k := by exact_mod_cast hl
    gcongr

/-- The cosine sum of a sequence over one period. -/
def cosineSum (m : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (len m), c x * Real.cos (freq m k * x)

theorem moment_wavePoly {m : ℕ} {c : ℕ → ℝ} (hc : ∀ x ≤ len m, c (len m - x) = c x) (k : ℕ) :
    moment c (wavePoly m k) = 2 * cosineSum m c k := by
  rw [wavePoly, map_sum, cosineSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [mul_add, map_add, moment_term, moment_term, hc x (Finset.mem_range.mp hx).le]
  ring

variable {m : ℕ} {c : ℕ → ℝ}

theorem Hankel.cosine_le (h : Hankel m c) (hc : ∀ x ≤ len m, c (len m - x) = c x) {l k : ℕ}
    (hl : l ≤ k) (hk : k ≤ m) : cosineSum m c k ≤ cosineSum m c l := by
  rcases hl.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hlt)
  have hcos := cos_freq_antitone hl (hk.trans (Nat.le_succ m))
  have hn : 0 ≤ moment c (wavePoly m l - wavePoly m (k+1)) := by
    rcases Nat.eq_zero_or_pos l with rfl | hp
    · rw [difference_zero hk, ← smul_eq_C_mul, map_smul, smul_eq_mul]
      refine mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hcos)) ?_
      have hb : TwoSquare 1 ((1+X)^2 : ℝ[X]) :=
        ⟨1+X, 0, by compute_degree, by simp, by ring⟩
      refine (hb.prod _).nonneg ?_ h
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hk), Finset.card_range]
      omega
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      have hlk : l < k := Nat.succ_lt_succ_iff.mp hlt
      have hlm : l < m := hlk.trans hk
      rw [Nat.succ_eq_add_one, difference_pair hk hlm hlk.ne, ← smul_eq_C_mul, map_smul,
        smul_eq_mul]
      refine mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hcos)) ?_
      have hb : TwoSquare 2 ((X^2-1)^2 : ℝ[X]) :=
        ⟨X^2-1, 0, by compute_degree, by simp, by ring⟩
      refine (hb.prod _).nonneg ?_ h
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hlk.ne, Finset.mem_range.mpr hlm⟩),
        Finset.card_erase_of_mem (Finset.mem_range.mpr hk), Finset.card_range]
      omega
  rw [map_sub, moment_wavePoly hc, moment_wavePoly hc] at hn
  linarith only [hn]

/-- Comparison with the zero frequency, including the antiperiodic one. -/
theorem Hankel.cosine_le_zero (h : Hankel m c) (hc : ∀ x ≤ len m, c (len m - x) = c x) {k : ℕ}
    (hk : k ≤ m+1) : cosineSum m c k ≤ cosineSum m c 0 := by
  rcases hk.eq_or_lt with rfl | hlt
  · have hcos := cos_freq_antitone (m := m) (Nat.zero_le (m+1)) le_rfl
    have hn : 0 ≤ moment c (wavePoly m 0 - wavePoly m (m+1)) := by
      rw [difference_half, ← smul_eq_C_mul, map_smul, smul_eq_mul]
      refine mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hcos)) ?_
      have hb : TwoSquare 0 (1 : ℝ[X]) := ⟨1, 0, by simp, by simp, by ring⟩
      refine (hb.prod _).nonneg ?_ h
      rw [Finset.card_range, zero_add]
    rw [map_sub, moment_wavePoly hc, moment_wavePoly hc] at hn
    linarith only [hn]
  · exact h.cosine_le hc (Nat.zero_le k) (Nat.lt_succ_iff.mp hlt)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
