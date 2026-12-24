module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Pool
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Fiber
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Random arrays whose weighted sums have moments of the order of the sum of the
squares of the weights. The field whose divergence is the array has bounded
moments, and the mean over a large cube is small,
continuity/scalar-variance/shell.md (15). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Stiffness.Compact (Moderate)
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Site → Ω → ℝ}

/-- The moments of weighted sums are bounded by the squares of the weights. -/
structure IsWhite (μ : Measure Ω) (F : Site → Ω → ℝ) : Prop where
  measurable : ∀ x, Measurable (F x)
  bound : ∃ B : ℝ, ∀ x ω, |F x ω| ≤ B
  moment : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Finset Site) (b : Site → ℝ),
    ∫ ω, (∑ x ∈ P, b x * F x ω) ^ (2 * n) ∂μ ≤ C * (∑ x ∈ P, b x ^ 2) ^ n

/-- A sum with multiplicities at most K. -/
theorem sum_multiple_le {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ (P : Finset Site) (b : Site → ℝ),
    ∫ ω, (∑ x ∈ P, b x * F x ω) ^ (2 * n) ∂μ ≤ C * (∑ x ∈ P, b x ^ 2) ^ n) {ι : Type*}
    (I : Finset ι) (ρ : ι → Site) {K : ℕ}
    (hK : open Classical in ∀ r, (I.filter fun i => ρ i = r).card ≤ K) :
    ∫ ω, (∑ i ∈ I, F (ρ i) ω) ^ (2 * n) ∂μ ≤ C * ((K:ℝ) * I.card) ^ n := by
  classical
  let c (r : Site) : ℕ := (I.filter fun i => ρ i = r).card
  have h1 (ω : Ω) : ∑ i ∈ I, F (ρ i) ω = ∑ r ∈ I.image ρ, (c r : ℝ) * F r ω := by
    rw [Finset.sum_comp (fun r => F r ω) ρ]
    exact Finset.sum_congr rfl fun r _ => nsmul_eq_mul _ _
  simp only [h1]
  refine (h (I.image ρ) fun r => c r).trans (mul_le_mul_of_nonneg_left ?_ hC)
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun r _ => sq_nonneg _) ?_ n
  have h2 : (I.card : ℝ) = ∑ r ∈ I.image ρ, (c r : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image ρ I
  rw [h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK r) (Nat.cast_nonneg _)

/-- The moments of the local field of one scale. -/
theorem stream_moment {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ (P : Finset Site) (b : Site → ℝ),
    ∫ ω, (∑ x ∈ P, b x * F x ω) ^ (2 * n) ∂μ ≤ C * (∑ x ∈ P, b x ^ 2) ^ n) (m : ℕ) (k : Fin 3)
    (x : Site) : ∫ ω, stream (side m k) k (fun x => F x ω) x ^ (2 * n) ∂μ ≤
      C * ((1/2 : ℝ) ^ m) ^ n := by
  classical
  let v := side m k
  let P : ℝ := (∏ j, v j : ℕ)
  let I := Finset.range (v k) ×ˢ grid v
  let ρ (i : ℕ × Site) : Site := x + (i.1 + 1) • (Pi.single k 1 : Site) + i.2
  have h2m : (0:ℝ) < 2 ^ m := by positivity
  have hP : (2 ^ m) ^ 3 ≤ P := by
    have h1 : ∏ _j : Fin 3, 2 ^ m ≤ ∏ j, v j := Finset.prod_le_prod fun j _ => (side_le m k j).1
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : (((2 ^ m) ^ 3 : ℕ) : ℝ) ≤ P := Nat.cast_le.mpr h1
    push_cast at h2
    exact h2
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hvk : v k = 2 ^ m := side_self m k
  have hI : (I.card : ℝ) = 2 ^ m * P := by
    rw [Finset.card_product, Finset.card_range, grid_card, hvk, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  have h1 := sum_multiple_le hC h I ρ (K := 2 ^ m) fun r => by
    rw [← hvk, ← Finset.card_range (v k)]
    refine Finset.card_le_card_of_injOn (fun i => i.1) (fun i hi => ?_) fun i hi j hj hij => ?_
    · exact (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).1
    · have h3 := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
      simp only [ρ] at h3 hij
      rw [hij] at h3
      exact Prod.ext hij (add_left_cancel h3)
  have h2 (ω : Ω) : stream v k (fun x => F x ω) x ^ (2 * n) =
      (∑ i ∈ I, F (ρ i) ω) ^ (2 * n) * ((2 * P) ^ (2 * n))⁻¹ := by
    change (-(∑ i ∈ I, F (ρ i) ω) / (2 * P)) ^ (2 * n) = _
    rw [div_pow, (even_two_mul n).neg_pow, div_eq_mul_inv]
  simp only [h2, v]
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  rw [hI, ← div_eq_mul_inv, pow_mul (2 * P) 2 n, mul_div_assoc, ← div_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) hC
  rw [div_le_iff₀ (by positivity), one_div, inv_pow]
  push_cast
  have h3 : ((2:ℝ) ^ m)⁻¹ * (2 * P) ^ 2 = 4 * P * (((2:ℝ) ^ m)⁻¹ * P) := by ring
  have h4 : (2 ^ m) ^ 2 ≤ ((2:ℝ) ^ m)⁻¹ * P := by
    rw [inv_mul_eq_div, le_div_iff₀ h2m]
    calc _ = ((2:ℝ) ^ m) ^ 3 := by ring
      _ ≤ P := hP
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left h4 hP0.le, mul_nonneg hP0.le (sq_nonneg ((2:ℝ) ^ m))]

/-- The moments of the mean over a large cube. -/
theorem pool_moment {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ (P : Finset Site) (b : Site → ℝ),
    ∫ ω, (∑ x ∈ P, b x * F x ω) ^ (2 * n) ∂μ ≤ C * (∑ x ∈ P, b x ^ 2) ^ n) {M l : ℕ} (hl : 1 ≤ l)
    (hM : l ≤ 2 ^ M) (x : Site) :
    ∫ ω, ((l:ℝ) * pool (side M 0) (fun x => F x ω) x) ^ (2 * n) ∂μ ≤ C := by
  classical
  let v := side M 0
  let P : ℝ := (∏ j, v j : ℕ)
  have hl0 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hP : (l:ℝ) ^ 2 ≤ P := by
    have h1 : ∏ _j : Fin 3, 2 ^ M ≤ ∏ j, v j := Finset.prod_le_prod fun j _ => (side_le M 0 j).1
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : l ^ 2 ≤ ∏ j, v j := by
      refine le_trans ?_ ((Nat.pow_le_pow_left hM 3).trans h1)
      exact Nat.pow_le_pow_right hl (by norm_num)
    have h3 : ((l ^ 2 : ℕ) : ℝ) ≤ P := Nat.cast_le.mpr h2
    push_cast at h3
    exact h3
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have h1 := sum_multiple_le hC h (grid v) (fun z => x + z) (K := 1) fun r => by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    exact add_left_cancel ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have h2 (ω : Ω) : ((l:ℝ) * pool v (fun x => F x ω) x) ^ (2 * n) =
      (∑ z ∈ grid v, F (x + z) ω) ^ (2 * n) * ((l:ℝ) / P) ^ (2 * n) := by
    change ((l:ℝ) * ((∑ z ∈ grid v, F (x + z) ω) / P)) ^ (2 * n) = _
    rw [← mul_pow]
    congr 1
    ring
  simp only [h2, v]
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  have h3 : ((grid (side M 0)).card : ℝ) = P := by rw [grid_card]
  rw [h3, Nat.cast_one, one_mul, mul_assoc, pow_mul, ← mul_pow]
  refine mul_le_of_le_one_right hC (pow_le_one₀ (by positivity) ?_)
  rw [div_pow, mul_div_assoc', div_le_one (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hP hP0.le]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
