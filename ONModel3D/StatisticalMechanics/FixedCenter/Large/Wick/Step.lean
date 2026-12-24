module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Form
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/-! Estimates for one complex step, dimer-hit/color-wick.md, lines 214–262. For a
sign the change of all forms is linear up to a cubic error, and a unit phase
annihilates the linear change of one real functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Finset
open scoped ComplexConjugate

section Expansion

variable {κ : Type*} [DecidableEq κ]

/-- The linear change of a function of finite sets. -/
def tilt (x : κ → ℂ) (p : Finset κ → ℂ) (S : Finset κ) : ℂ := ∑ s ∈ S, x s * p (S.erase s)

theorem norm_hermite_sign {g : ℝ} (hg : g = 1 ∨ g = -1) (n : ℕ) :
    ‖hermite (g : ℂ) n‖ = ‖hermite (1 : ℂ) n‖ := by
  rcases hg with rfl | rfl
  · simp
  · rw [Complex.ofReal_neg, Complex.ofReal_one, hermite_neg]
    simp

/-- The change is linear up to third order. -/
theorem norm_expansion_le (N : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (g : ℝ), (g = 1 ∨ g = -1) →
    ∀ (x : κ → ℂ) (p : Finset κ → ℂ) (Y B : ℝ), 0 ≤ Y → Y ≤ 1 → (∀ s, ‖x s‖ ≤ Y) →
      (∀ T, ‖p T‖ ≤ B) → ∀ S : Finset κ, S.card ≤ N →
        ‖∑ A ∈ S.powerset, hermite (g : ℂ) A.card * (∏ s ∈ A, x s) * p (S \ A) -
          (p S + g * tilt x p S)‖ ≤ c * Y ^ 3 * B := by
  refine ⟨∑ j ∈ range N, 2 ^ N * ‖hermite (1 : ℂ) (j + 3)‖, by positivity, ?_⟩
  intro g hg x p Y B hY hY1 hx hp S hS
  have hB : 0 ≤ B := (norm_nonneg _).trans (hp ∅)
  let F (A : Finset κ) : ℂ := hermite (g : ℂ) A.card * (∏ s ∈ A, x s) * p (S \ A)
  let a (j : ℕ) : ℂ := ∑ A ∈ powersetCard j S, F A
  have hz (j : ℕ) (hj : S.card < j) : a j = 0 := by
    simp only [a, powersetCard_eq_empty.mpr hj, sum_empty]
  have h0 : a 0 = p S := by simp [a, F, hermite]
  have h1 : a 1 = g * tilt x p S := by
    simp only [a, F, powersetCard_one, sum_map, tilt, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    simp [hermite, sdiff_singleton_eq_erase, mul_assoc]
  have hg2 : (g : ℂ) * g = 1 := by rcases hg with rfl | rfl <;> simp
  have h2 : a 2 = 0 := by
    refine sum_eq_zero fun A hA => ?_
    have : hermite (g : ℂ) 2 = 0 := by simp [hermite, hg2]
    simp only [F, (mem_powersetCard.mp hA).2, this, zero_mul]
  have he : ∑ A ∈ S.powerset, F A = p S + g * tilt x p S + ∑ j ∈ range S.card, a (j + 3) := by
    rw [sum_powerset]
    change ∑ j ∈ range (S.card + 1), a j = _
    have h3 : ∑ j ∈ range (S.card + 3), a j = ∑ j ∈ range (S.card + 1), a j := by
      rw [sum_range_succ, sum_range_succ _ (S.card + 1), hz _ (by omega), hz _ (by omega),
        add_zero, add_zero]
    rw [← h3, sum_range_succ', sum_range_succ', sum_range_succ', h2, h1, h0]
    ring
  change ‖∑ A ∈ S.powerset, F A - _‖ ≤ _
  rw [he, add_sub_cancel_left, sum_mul, sum_mul]
  have hj (j : ℕ) : ‖a (j + 3)‖ ≤ 2 ^ N * ‖hermite (1 : ℂ) (j + 3)‖ * Y ^ 3 * B := by
    have hF : ∀ A ∈ powersetCard (j + 3) S, ‖F A‖ ≤ ‖hermite (1 : ℂ) (j + 3)‖ * Y ^ 3 * B := by
      intro A hA
      have hc := (mem_powersetCard.mp hA).2
      have hprod : ‖∏ s ∈ A, x s‖ ≤ Y ^ 3 := by
        rw [norm_prod]
        refine (prod_le_prod₀ (fun s _ => norm_nonneg _) fun s _ => hx s).trans ?_
        rw [prod_const, hc]
        exact pow_le_pow_of_le_one hY hY1 (by omega)
      simp only [F]
      rw [norm_mul, norm_mul, hc, norm_hermite_sign hg]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)) (hp _) (norm_nonneg _)
        (by positivity)
    refine (norm_sum_le_of_le _ hF).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have e : 2 ^ N * ‖hermite (1 : ℂ) (j + 3)‖ * Y ^ 3 * B =
        2 ^ N * (‖hermite (1 : ℂ) (j + 3)‖ * Y ^ 3 * B) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [card_powersetCard]
    have : S.card.choose (j + 3) ≤ 2 ^ N :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hS)
    exact_mod_cast this
  refine (norm_sum_le_of_le _ fun j _ => hj j).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono hS) fun j _ _ => by positivity

end Expansion

section Phase

variable {ι : Type*} [DecidableEq ι]

/-- A unit phase for which one real functional has no linear change. -/
theorem exists_phase (y : ι → ℝ) (p : Finset (ι ⊕ ι) → ℂ)
    (ρ : (Finset (ι ⊕ ι) → ℂ) →ₗ[ℝ] ℝ) : ∃ e : ℂ, ‖e‖ = 1 ∧ ρ (tilt (step e y) p) = 0 := by
  have hl (e : ℂ) : tilt (step e y) p =
      e.re • tilt (step 1 y) p + e.im • tilt (step Complex.I y) p := by
    funext S
    simp only [tilt, Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    have h : step e y s = e.re * step 1 y s + e.im * step Complex.I y s := by
      have he := Complex.re_add_im e
      have hc : conj e = e.re - e.im * Complex.I := by
        apply Complex.ext <;> simp
      rcases s with s | s
      · simp only [step, mirror, Sum.elim_inl, map_mul, Complex.conj_ofReal, map_one,
          Complex.conj_I, hc]
        ring
      · simp only [step, mirror, Sum.elim_inr]
        linear_combination -(y s : ℂ) * he
    rw [h]
    ring
  set a := ρ (tilt (step 1 y) p) with ha
  set b := ρ (tilt (step Complex.I y) p) with hb
  by_cases h : a = 0 ∧ b = 0
  · exact ⟨1, by simp, h.1⟩
  let z : ℂ := ⟨-b, a⟩
  have hz : z ≠ 0 := fun hz => h ⟨by simpa [z] using congrArg Complex.im hz,
    by simpa [z] using congrArg Complex.re hz⟩
  refine ⟨((‖z‖⁻¹ : ℝ) : ℂ) * z, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  · rw [hl, map_add, map_smul, map_smul, ← ha, ← hb, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    simp only [z, smul_eq_mul]
    ring

end Phase

section Gauge

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A positive weight which grows by a constant factor in a symmetric step. -/
def gauge (u : κ → ℝ) : ℝ := ∑ σ : κ → ℤˣ, Real.exp (∑ j, ((σ j : ℤ) : ℝ) * u j)

theorem exp_abs_le_gauge (u : κ → ℝ) : Real.exp (∑ j, |u j|) ≤ gauge u := by
  let σ (j : κ) : ℤˣ := if 0 ≤ u j then 1 else -1
  have h : ∑ j, |u j| = ∑ j, ((σ j : ℤ) : ℝ) * u j := sum_congr rfl fun j _ => by
    by_cases hj : 0 ≤ u j
    · simp [σ, hj, abs_of_nonneg hj]
    · simp [σ, hj, abs_of_neg (not_le.mp hj)]
  rw [h]
  exact single_le_sum (f := fun σ : κ → ℤˣ => Real.exp (∑ j, ((σ j : ℤ) : ℝ) * u j))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ σ)

theorem gauge_step (u h : κ → ℝ) {H : ℝ} (hH : ∑ j, |h j| ≤ H) :
    gauge (fun j => u j + h j) + gauge (fun j => u j - h j) ≤ 2 * (Real.exp (H ^ 2 / 2) * gauge u) := by
  simp only [gauge, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  set a := ∑ j, ((σ j : ℤ) : ℝ) * u j
  set b := ∑ j, ((σ j : ℤ) : ℝ) * h j with hb
  have h1 : ∑ j, ((σ j : ℤ) : ℝ) * (u j + h j) = a + b := by simp only [mul_add, sum_add_distrib, a, b]
  have h2 : ∑ j, ((σ j : ℤ) : ℝ) * (u j - h j) = a - b := by simp only [mul_sub, sum_sub_distrib, a, b]
  have h3 : |b| ≤ H := by
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)).trans hH
    rw [abs_mul]
    rcases Int.units_eq_one_or (σ j) with h | h <;> simp [h]
  rw [h1, h2, sub_eq_add_neg, Real.exp_add, Real.exp_add]
  have h4 : Real.exp b + Real.exp (-b) = 2 * Real.cosh b := by
    rw [Real.cosh_eq]
    ring
  have h5 : Real.cosh b ≤ Real.exp (H ^ 2 / 2) := by
    refine (Real.cosh_le_exp_half_sq b).trans (Real.exp_le_exp.mpr ?_)
    have : b ^ 2 ≤ H ^ 2 := by
      rw [← sq_abs b]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    linarith
  calc Real.exp a * Real.exp b + Real.exp a * Real.exp (-b) = 2 * (Real.cosh b * Real.exp a) := by
        rw [← mul_add, h4]
        ring
    _ ≤ _ := by gcongr

theorem gauge_nonneg (u : κ → ℝ) : 0 ≤ gauge u := sum_nonneg fun _ _ => (Real.exp_pos _).le

/-- Powers of the total size are bounded by the weight. -/
theorem size_pow_le_gauge (a : ℝ) (ha : 0 ≤ a) (n : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ u : κ → ℝ,
    (a + ∑ j, |u j|) ^ n ≤ c * gauge u := by
  refine ⟨n.factorial * Real.exp a, by positivity, fun u => ?_⟩
  have h0 : 0 ≤ a + ∑ j, |u j| := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ h0 n
  rw [div_le_iff₀ (by positivity), Real.exp_add] at h1
  refine h1.trans ?_
  calc _ = n.factorial * Real.exp a * Real.exp (∑ j, |u j|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_abs_le_gauge u) (by positivity)

end Gauge

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
