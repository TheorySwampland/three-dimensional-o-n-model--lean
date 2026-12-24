module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Visible

/-! A rotation has norm at most `n` on polynomials of degree `n`, as used in
the spherical cutoff of center-kernel/projection.md, lines 176–200. Iterates
grow at most like the powers of the degree, and the mean square norms of
the iterates are logarithmically convex. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MeasureTheory MvPolynomial LeeYang

variable {I : Type*} {N : ℕ+} {a j : Fin N} {r : I → ℝ}

/-- All iterates of the rotation are bounded by a multiple of powers of `n`. -/
def Growth (a j : Fin N) (r : I → ℝ) (n : ℕ) (p : Poly I N) : Prop :=
  ∃ c, 0 ≤ c ∧ ∀ (m : ℕ) (σ : I → Spin N), |ev ((rot a j r)^[m] p) σ| ≤ c * (n : ℝ) ^ m

theorem iterate_zero (m : ℕ) : (rot a j r)^[m] (0 : Poly I N) = 0 :=
  Function.iterate_fixed (map_zero _) m

theorem iterate_add (m : ℕ) (p q : Poly I N) :
    (rot a j r)^[m] (p + q) = (rot a j r)^[m] p + (rot a j r)^[m] q := by
  induction m generalizing p q with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply, map_add, ih]

theorem growth_zero (n : ℕ) : Growth a j r n (0 : Poly I N) :=
  ⟨0, le_rfl, fun m σ => by rw [iterate_zero, ev_zero, abs_zero, zero_mul]⟩

theorem Growth.add {n : ℕ} {p q : Poly I N} (hp : Growth a j r n p) (hq : Growth a j r n q) :
    Growth a j r n (p + q) := by
  obtain ⟨c, hc, h⟩ := hp
  obtain ⟨d, hd, k⟩ := hq
  refine ⟨c + d, add_nonneg hc hd, fun m σ => ?_⟩
  rw [iterate_add, ev_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h m σ) (k m σ))

theorem Growth.mono {n l : ℕ} {p : Poly I N} (hp : Growth a j r n p) (h : n ≤ l) :
    Growth a j r l p := by
  obtain ⟨c, hc, k⟩ := hp
  exact ⟨c, hc, fun m σ => (k m σ).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg n) (Nat.cast_le.mpr h) m) hc)⟩

theorem iterate_mul_le (m : ℕ) {n l : ℕ} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) {p q : Poly I N}
    (hp : ∀ m σ, |ev ((rot a j r)^[m] p) σ| ≤ c * (n : ℝ) ^ m)
    (hq : ∀ m σ, |ev ((rot a j r)^[m] q) σ| ≤ d * (l : ℝ) ^ m) (σ : I → Spin N) :
    |ev ((rot a j r)^[m] (p * q)) σ| ≤ c * d * ((n : ℝ) + l) ^ m := by
  induction m generalizing p q c d with
  | zero =>
    have h := hp 0 σ
    have k := hq 0 σ
    simp only [Function.iterate_zero, id, pow_zero, mul_one] at h k ⊢
    rw [ev_mul, abs_mul]
    exact mul_le_mul h k (abs_nonneg _) hc
  | succ m ih =>
    have h1 : ∀ m σ, |ev ((rot a j r)^[m] (rot a j r p)) σ| ≤ c * n * (n : ℝ) ^ m := fun m σ => by
      rw [mul_assoc, ← pow_succ']
      exact hp (m + 1) σ
    have h2 : ∀ m σ, |ev ((rot a j r)^[m] (rot a j r q)) σ| ≤ d * l * (l : ℝ) ^ m := fun m σ => by
      rw [mul_assoc, ← pow_succ']
      exact hq (m + 1) σ
    rw [Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul, iterate_add,
      ev_add, mul_comm q]
    refine (abs_add_le _ _).trans ((add_le_add (ih hc (by positivity) hp h2)
      (ih (by positivity) hd h1 hq)).trans_eq ?_)
    ring

theorem Growth.mul {n l : ℕ} {p q : Poly I N} (hp : Growth a j r n p) (hq : Growth a j r l q) :
    Growth a j r (n + l) (p * q) := by
  obtain ⟨c, hc, h⟩ := hp
  obtain ⟨d, hd, k⟩ := hq
  refine ⟨c * d, mul_nonneg hc hd, fun m σ => ?_⟩
  rw [Nat.cast_add]
  exact iterate_mul_le m hc hd h k σ

theorem growth_C (c : ℝ) : Growth a j r 0 (C c : Poly I N) := by
  refine ⟨|c|, abs_nonneg c, fun m σ => ?_⟩
  cases m with
  | zero => simp
  | succ m =>
    rw [Function.iterate_succ_apply, show rot a j r (C c) = 0 from (rot a j r).map_algebraMap c,
      iterate_zero, ev_zero, abs_zero]
    positivity

theorem iterate_X (haj : a ≠ j) (hr : ∀ i, |r i| ≤ 1) (i : I) (k : Fin N) (m : ℕ) :
    ∃ c : ℝ, |c| ≤ 1 ∧ ∃ l, (rot a j r)^[m] (X (i, k) : Poly I N) = C c * X (i, l) := by
  induction m with
  | zero => exact ⟨1, by simp, k, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc, l, h⟩ := ih
    have hs : rot a j r (C c * X (i, l) : Poly I N) = C c * rot a j r (X (i, l)) := by
      rw [← smul_eq_C_mul, ← smul_eq_C_mul, Derivation.map_smul]
    have hb : |c * r i| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul hc (hr i) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [Function.iterate_succ_apply', h, hs]
    by_cases hj : l = j
    · refine ⟨c * r i, hb, a, ?_⟩
      rw [hj, rot_X_target, C_mul, mul_assoc]
    by_cases ha : l = a
    · refine ⟨-(c * r i), by rwa [abs_neg], j, ?_⟩
      rw [ha, rot_X_source haj, C_neg, C_mul]
      ring
    · refine ⟨0, by simp, l, ?_⟩
      rw [rot_X_other hj ha, C_0, zero_mul, mul_zero]

theorem growth_X (haj : a ≠ j) (hr : ∀ i, |r i| ≤ 1) (x : I × Fin N) :
    Growth a j r 1 (X x : Poly I N) := by
  refine ⟨1, zero_le_one, fun m σ => ?_⟩
  obtain ⟨c, hc, l, h⟩ := iterate_X haj hr x.1 x.2 m
  rw [show (X x : Poly I N) = X (x.1, x.2) from rfl, h, ev_mul, ev_C, abs_mul, Nat.cast_one,
    one_pow, mul_one]
  exact (mul_le_mul hc (abs_ev_X_le _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem growth_monomial (haj : a ≠ j) (hr : ∀ i, |r i| ≤ 1) (s : I × Fin N →₀ ℕ) (c : ℝ) :
    Growth a j r (s.sum fun _ e => e) (monomial s c : Poly I N) := by
  induction s using Finsupp.induction_linear generalizing c with
  | zero => exact growth_C c
  | add s t hs ht =>
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ← mul_one c, ← monomial_mul_monomial]
    exact (hs c).mul (ht 1)
  | single x e =>
    rw [Finsupp.sum_single_index rfl]
    induction e generalizing c with
    | zero =>
      rw [Finsupp.single_zero]
      exact growth_C c
    | succ e ih =>
      rw [Finsupp.single_add, ← mul_one c, ← monomial_mul_monomial]
      exact (ih c).mul (growth_X haj hr x)

theorem growth_of_totalDegree_le (haj : a ≠ j) (hr : ∀ i, |r i| ≤ 1) {n : ℕ} {p : Poly I N}
    (hp : p.totalDegree ≤ n) : Growth a j r n p := by
  classical
  rw [← support_sum_monomial_coeff p]
  refine Finset.sum_induction _ (Growth a j r n) (fun _ _ => Growth.add) (growth_zero n) ?_
  exact fun s hs => (growth_monomial haj hr s _).mono ((le_totalDegree hs).trans hp)

/-- The ratio of consecutive terms of a logarithmically convex sequence is at
most the exponential rate of the sequence. -/
theorem first_le_of_convex {A : ℕ → ℝ} {B c : ℝ} (hA : ∀ m, 0 ≤ A m)
    (hc : ∀ m, A (m + 1) ^ 2 ≤ A m * A (m + 2)) (hB : 0 ≤ B) (h : ∀ m, A m ≤ c * B ^ m) :
    A 1 ≤ B * A 0 := by
  by_contra hn
  push Not at hn
  have h1 : 0 < A 1 := (mul_nonneg hB (hA 0)).trans_lt hn
  have h0 : 0 < A 0 := by
    refine (hA 0).lt_of_ne fun he => ?_
    have := hc 0
    rw [← he, zero_mul] at this
    exact h1.ne' (sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _)))
  let ρ := A 1 / A 0
  have hρ : 0 < ρ := div_pos h1 h0
  have hs (m : ℕ) : 0 < A m ∧ ρ * A m ≤ A (m + 1) := by
    induction m with
    | zero => exact ⟨h0, (div_mul_cancel₀ _ h0.ne').le⟩
    | succ m ih =>
      have hm : 0 < A (m + 1) := (mul_pos hρ ih.1).trans_le ih.2
      refine ⟨hm, le_of_mul_le_mul_left ?_ ih.1⟩
      calc A m * (ρ * A (m + 1)) = ρ * A m * A (m + 1) := by ring
        _ ≤ A (m + 1) * A (m + 1) := mul_le_mul_of_nonneg_right ih.2 hm.le
        _ = A (m + 1) ^ 2 := (sq _).symm
        _ ≤ _ := hc m
  have hp (m : ℕ) : ρ ^ m * A 0 ≤ A m := by
    induction m with
    | zero => rw [pow_zero, one_mul]
    | succ m ih =>
      calc ρ ^ (m + 1) * A 0 = ρ * (ρ ^ m * A 0) := by ring
        _ ≤ ρ * A m := mul_le_mul_of_nonneg_left ih hρ.le
        _ ≤ _ := (hs m).2
  have hlt : B < ρ := (lt_div_iff₀ h0).mpr hn
  rcases hB.eq_or_lt with hz | hB
  · have := (hs 1).1.trans_le (h 1)
    rw [← hz, pow_one, mul_zero] at this
    exact this.false
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hB).mpr hlt)
  obtain ⟨m, hm⟩ := (ht.eventually_gt_atTop (c / A 0)).exists
  rw [div_pow, div_lt_div_iff₀ h0 (pow_pos hB m)] at hm
  exact (((hp m).trans (h m)).trans_lt hm).false

variable [Fintype I]

theorem sq_integral_mul_le (p q : Poly I N) :
    (∫ σ, ev p σ * ev q σ ∂prior I N) ^ 2 ≤
      (∫ σ, ev p σ ^ 2 ∂prior I N) * ∫ σ, ev q σ ^ 2 ∂prior I N := by
  have h (t : ℝ) : 0 ≤ (∫ σ, ev p σ ^ 2 ∂prior I N) * (t * t) +
      (2 * ∫ σ, ev p σ * ev q σ ∂prior I N) * t + ∫ σ, ev q σ ^ 2 ∂prior I N := by
    have hi : 0 ≤ ∫ σ, ev ((t • p + q) ^ 2) σ ∂prior I N :=
      integral_nonneg fun σ => (sq_nonneg _).trans_eq (ev_pow _ _ _).symm
    have he : (t • p + q) ^ 2 = (t * t) • p ^ 2 + (2 * t) • (p * q) + q ^ 2 := by
      simp only [smul_eq_C_mul, C_mul]
      rw [show (C 2 : Poly I N) = 2 from map_ofNat C 2]
      ring
    rw [he, integral_ev_add, integral_ev_add, integral_ev_smul, integral_ev_smul] at hi
    simp only [ev_pow, ev_mul] at hi
    linarith only [hi]
  have hd := discrim_le_zero h
  rw [discrim] at hd
  linarith only [hd]

theorem integral_sq_rot (haj : a ≠ j) (r : I → ℝ) (p : Poly I N) :
    ∫ σ, ev (rot a j r p) σ ^ 2 ∂prior I N =
      -∫ σ, ev p σ * ev (rot a j r (rot a j r p)) σ ∂prior I N := by
  have h := integral_rot haj r (p * rot a j r p)
  simp only [Derivation.leibniz, smul_eq_mul, ev_add, ev_mul] at h
  rw [integral_add (integrable_ev_mul _ (continuous_ev _))
    (integrable_ev_mul _ (continuous_ev _))] at h
  simp only [sq]
  linarith only [h]

theorem integral_rot_sq_le (haj : a ≠ j) (hr : ∀ i, |r i| ≤ 1) {n : ℕ} {p : Poly I N}
    (hp : p.totalDegree ≤ n) :
    ∫ σ, ev (rot a j r p) σ ^ 2 ∂prior I N ≤ (n : ℝ) ^ 2 * ∫ σ, ev p σ ^ 2 ∂prior I N := by
  obtain ⟨c, _, h⟩ := growth_of_totalDegree_le haj hr hp
  refine first_le_of_convex (A := fun m => ∫ σ, ev ((rot a j r)^[m] p) σ ^ 2 ∂prior I N)
    (c := c ^ 2) (fun m => integral_nonneg fun σ => sq_nonneg _) (fun m => ?_) (sq_nonneg _)
    (fun m => ?_)
  · have he := integral_sq_rot haj r ((rot a j r)^[m] p)
    simp only [Function.iterate_succ_apply'] at he ⊢
    rw [he, neg_sq]
    exact sq_integral_mul_le _ _
  · have hb (σ : I → Spin N) : ev ((rot a j r)^[m] p) σ ^ 2 ≤ c ^ 2 * ((n : ℝ) ^ 2) ^ m := by
      rw [← sq_abs, ← pow_mul, mul_comm 2 m, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (h m σ) 2
    refine (integral_mono (integrable_sq _) (integrable_const _) hb).trans_eq ?_
    simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
