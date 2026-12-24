module

public import ONModel3D.Definition
public import Mathlib.Order.Monotone.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Decay of an order-preserving reversible chain on a finite partially ordered
set. Let `T` be a centered observable whose pairing with increasing functions
decreases by a fixed factor in each step. If `K T ± F` are increasing, then the
powers of the chain on `F` decay with the same factor. Log-convexity turns this
into a lower bound for the Dirichlet form of `F`, without spectral theory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}

/-- The pairing with the weight `w`. -/
def pair (w f g : Ω → ℝ) : ℝ := ∑ x, w x * (f x * g x)

theorem pair_comm (w f g : Ω → ℝ) : pair w f g = pair w g f := by
  simp only [pair, mul_comm (f _)]

theorem pair_add_left (w f f' g : Ω → ℝ) : pair w (f + f') g = pair w f g + pair w f' g := by
  simp only [pair, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

theorem pair_smul_left (w : Ω → ℝ) (c : ℝ) (f g : Ω → ℝ) :
    pair w (c • f) g = c * pair w f g := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem pair_self_nonneg (hw : ∀ x, 0 ≤ w x) (f : Ω → ℝ) : 0 ≤ pair w f f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (mul_self_nonneg _)

theorem pair_sq_le (hw : ∀ x, 0 ≤ w x) (f g : Ω → ℝ) :
    pair w f g ^ 2 ≤ pair w f f * pair w g g := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => Real.sqrt (w x) * f x)
    fun x => Real.sqrt (w x) * g x
  have e (a b : Ω → ℝ) (x : Ω) : Real.sqrt (w x) * a x * (Real.sqrt (w x) * b x) =
      w x * (a x * b x) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw x)]
  simpa only [sq (Real.sqrt _ * _), e, pair] using h

variable [Preorder Ω]

/-- One step of a reversible order-preserving chain, and an observable `T`
that loses the fraction `δ` of its pairing with increasing functions in one
step, up to the error `ε` per unit of the supremum norm. -/
structure Contracts (w : Ω → ℝ) (R : (Ω → ℝ) →ₗ[ℝ] Ω → ℝ) (T : Ω → ℝ) (δ ε : ℝ) : Prop where
  pos : ∀ x, 0 < w x
  symm : ∀ f g, pair w (R f) g = pair w f (R g)
  mono : ∀ f, Monotone f → Monotone (R f)
  bound : ∀ (f : Ω → ℝ) (B : ℝ), (∀ x, |f x| ≤ B) → ∀ x, |R f x| ≤ B
  assoc : ∀ f g, Monotone f → Monotone g →
    pair w f 1 * pair w g 1 ≤ pair w 1 1 * pair w f g
  center : pair w T 1 = 0
  step : ∀ (U : Ω → ℝ) (B : ℝ), Monotone U → (∀ x, |U x| ≤ B) →
    pair w (R U) T ≤ (1 - δ) * pair w U T + δ * (ε * B)

variable {R : (Ω → ℝ) →ₗ[ℝ] Ω → ℝ} {T F : Ω → ℝ} {δ ε K B : ℝ}

theorem Contracts.iterate_symm (h : Contracts w R T δ ε) (n : ℕ) (f g : Ω → ℝ) :
    pair w ((R ^ n) f) g = pair w f ((R ^ n) g) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have e : (R ^ (n + 1)) g = R ((R ^ n) g) := by rw [pow_succ', mul_apply_eq_comp]
    rw [e, ← h.symm, ← ih, pow_succ, mul_apply_eq_comp]

theorem Contracts.iterate_mono (h : Contracts w R T δ ε) (n : ℕ) (hF : Monotone F) :
    Monotone ((R ^ n) F) := by
  induction n with
  | zero => exact hF
  | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact h.mono _ ih

theorem Contracts.iterate_bound (h : Contracts w R T δ ε) (n : ℕ) (hF : ∀ x, |F x| ≤ B) :
    ∀ x, |(R ^ n) F x| ≤ B := by
  induction n with
  | zero => exact hF
  | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact h.bound _ _ ih

theorem Contracts.iterate_pair (h : Contracts w R T δ ε) (hδ₁ : δ ≤ 1)
    (hB : 0 ≤ ε * B) (n : ℕ) (hF : Monotone F) (hb : ∀ x, |F x| ≤ B) :
    pair w ((R ^ n) F) T ≤ (1 - δ) ^ n * pair w F T + ε * B := by
  induction n with
  | zero => simpa using hB
  | succ n ih =>
    have h1 := h.step _ B (h.iterate_mono n hF) (h.iterate_bound n hb)
    have h2 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hδ₁)
    rw [pow_succ', mul_apply_eq_comp, pow_succ']
    linarith

/-- An increasing function pairs with `F` at most as with `K T`. -/
theorem Contracts.abs_pair_le (h : Contracts w R T δ ε) {G : Ω → ℝ} (hG : Monotone G)
    (hF : pair w F 1 = 0) (hp : Monotone (K • T + F)) (hm : Monotone (K • T - F)) :
    |pair w G F| ≤ K * pair w G T := by
  have hz : 0 < pair w 1 1 ∨ IsEmpty Ω := by
    rcases isEmpty_or_nonempty Ω with he | he
    · exact .inr he
    · refine .inl (Finset.sum_pos (fun x _ => ?_) Finset.univ_nonempty)
      simpa using h.pos x
  rcases hz with hz | hz
  · have e (s : ℝ) : pair w (K • T + s • F) 1 = 0 := by
      rw [pair_add_left, pair_smul_left, pair_smul_left, h.center, hF]
      simp
    have e' (s : ℝ) : pair w G (K • T + s • F) = K * pair w G T + s * pair w G F := by
      rw [pair_comm, pair_add_left, pair_smul_left, pair_smul_left, pair_comm w T, pair_comm w F]
    have h1 := h.assoc G (K • T + (1 : ℝ) • F) hG (by simpa using hp)
    have h2 := h.assoc G (K • T + (-1 : ℝ) • F) hG (by simpa [sub_eq_add_neg] using hm)
    rw [e, e', mul_zero] at h1 h2
    have h3 := nonneg_of_mul_nonneg_right h1 hz
    have h4 := nonneg_of_mul_nonneg_right h2 hz
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp [pair]

/-- The even powers decay at the rate of `T`. -/
theorem Contracts.iterate_self_le (h : Contracts w R T δ ε) (hδ₁ : δ ≤ 1)
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hF : pair w F 1 = 0) (hp : Monotone (K • T + F)) (hm : Monotone (K • T - F))
    (hbp : ∀ x, |(K • T + F) x| ≤ B) (hbm : ∀ x, |(K • T - F) x| ≤ B) (n : ℕ) :
    pair w ((R ^ n) F) ((R ^ n) F) ≤ K * ((1 - δ) ^ (2 * n) * (K * pair w T T) + ε * B) := by
  have hs : pair w ((R ^ n) F) ((R ^ n) F) = pair w ((R ^ (2 * n)) F) F := by
    rw [← h.iterate_symm, two_mul, pow_add, mul_apply_eq_comp]
  have hd : (2 : ℝ) • F = (K • T + F) - (K • T - F) := by
    ext x
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  have h1 := (abs_le.mp (h.abs_pair_le (h.iterate_mono (2 * n) hp) hF hp hm)).2
  have h2 := (abs_le.mp (h.abs_pair_le (h.iterate_mono (2 * n) hm) hF hp hm)).1
  have h3 := h.iterate_pair hδ₁ (mul_nonneg hε hB) (2 * n) hp hbp
  have h4 := h.iterate_pair hδ₁ (mul_nonneg hε hB) (2 * n) hm hbm
  have h5 : 2 * pair w ((R ^ (2 * n)) F) F =
      pair w ((R ^ (2 * n)) (K • T + F)) F - pair w ((R ^ (2 * n)) (K • T - F)) F := by
    rw [← pair_smul_left, ← map_smul, hd, map_sub, sub_eq_add_neg, pair_add_left,
      ← neg_one_smul ℝ ((R ^ (2 * n)) (K • T - F)), pair_smul_left]
    ring
  have h6 : pair w (K • T + F) T + pair w (K • T - F) T = 2 * (K * pair w T T) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ F, pair_add_left, pair_add_left, pair_smul_left,
      pair_smul_left]
    ring
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hK
  have h8 : (1 - δ) ^ (2 * n) * pair w (K • T + F) T + ε * B +
      ((1 - δ) ^ (2 * n) * pair w (K • T - F) T + ε * B) =
      2 * ((1 - δ) ^ (2 * n) * (K * pair w T T) + ε * B) := by
    linear_combination (1 - δ) ^ (2 * n) * h6
  rw [h8] at h7
  rw [hs]
  linarith

/-- Log-convexity of the squared norms along a symmetric operator. -/
theorem Contracts.pow_le (h : Contracts w R T δ ε) {q : ℝ} (hq : 0 ≤ q)
    (h0 : q * pair w F F ≤ pair w (R F) F) (n : ℕ) :
    q ^ (2 * n) * pair w F F ≤ pair w ((R ^ n) F) ((R ^ n) F) := by
  have hw (x : Ω) : 0 ≤ w x := (h.pos x).le
  let g (k : ℕ) := pair w ((R ^ k) F) ((R ^ k) F)
  have hg (k : ℕ) : 0 ≤ g k := pair_self_nonneg hw _
  have hconv (k : ℕ) : g (k + 1) ^ 2 ≤ g k * g (k + 2) := by
    have h1 : g (k + 1) = pair w ((R ^ k) F) ((R ^ (k + 2)) F) := by
      change pair w ((R ^ (k + 1)) F) _ = _
      have e (m : ℕ) : (R ^ (m + 1)) F = R ((R ^ m) F) := by rw [pow_succ', mul_apply_eq_comp]
      rw [e (k + 1), ← h.symm, ← e]
    rw [h1]
    exact pair_sq_le hw _ _
  have hone : q ^ 2 * g 0 ≤ g 1 := by
    rcases (hg 0).eq_or_lt with hz | hz
    · rw [← hz, mul_zero]
      exact hg 1
    have h2 := pair_sq_le hw (R F) F
    have h3 := pow_le_pow_left₀ (mul_nonneg hq (hg 0)) h0 2
    have h4 : (q * g 0) ^ 2 ≤ g 1 * g 0 := by
      refine h3.trans (h2.trans_eq ?_)
      simp [g]
    refine le_of_mul_le_mul_right ?_ hz
    linarith [show (q * g 0) ^ 2 = q ^ 2 * g 0 * g 0 by ring]
  have hstep (k : ℕ) : q ^ 2 * g k ≤ g (k + 1) := by
    induction k with
    | zero => exact hone
    | succ k ih =>
      rcases (hg (k + 1)).eq_or_lt with hz | hz
      · rw [← hz, mul_zero]
        exact hg _
      refine le_of_mul_le_mul_right ?_ hz
      calc q ^ 2 * g (k + 1) * g (k + 1) = q ^ 2 * g (k + 1) ^ 2 := by ring
        _ ≤ q ^ 2 * (g k * g (k + 2)) := mul_le_mul_of_nonneg_left (hconv k) (sq_nonneg q)
        _ = q ^ 2 * g k * g (k + 2) := by ring
        _ ≤ g (k + 1) * g (k + 2) := mul_le_mul_of_nonneg_right ih (hg _)
        _ = g (k + 1 + 1) * g (k + 1) := mul_comm _ _
  change q ^ (2 * n) * g 0 ≤ g n
  induction n with
  | zero => simp
  | succ n ih =>
    refine le_trans ?_ (hstep n)
    calc q ^ (2 * (n + 1)) * g 0 = q ^ 2 * (q ^ (2 * n) * g 0) := by ring
      _ ≤ q ^ 2 * g n := mul_le_mul_of_nonneg_left ih (sq_nonneg q)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap
end
