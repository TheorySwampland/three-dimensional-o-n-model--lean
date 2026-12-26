module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Group.Operator
import Mathlib.Tactic

/-! The sum of squared transverse two-point functions on a cube. We take
dyadic differences of the two block averages. In each difference one
side uses the edge bound and the other uses its block second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Group

open MeasureTheory LeeYang PhaseDiagram Moderate
open Record (Regular continuous_site continuous_block integrable_continuous)
open Domination (block)

variable {N : ℕ+} {k : ℕ} {S : Set (Spin N → ℝ)} {F : Spin N → ℝ} {C r : ℝ}
  {μ : Measure (DyadicTorus k → Spin N)} [IsProbabilityMeasure μ]
local notation "T" => DyadicTorus k
local notation "Ω" => (DyadicTorus k → Spin N)

def gram (μ : Measure Ω) (F : Spin N → ℝ) (j : ℕ) (x y : T) : ℝ :=
  ∫ ω, smooth F j x ω * smooth F j y ω ∂μ

def layer (μ : Measure Ω) (F : Spin N → ℝ) (j n : ℕ) (x y : T) : ℝ :=
  ∫ ω, (smooth F j x ω - smooth F (j+1) x ω) * smooth F n y ω ∂μ

omit [IsProbabilityMeasure μ] in
theorem gram_diff [IsFiniteMeasure μ] (hf : Continuous F) (j : ℕ) (x y : T) :
    gram μ F j x y - gram μ F (j+1) x y =
      layer μ F j j x y + layer μ F j (j+1) y x := by
  have hi (m n : ℕ) (x y : T) :
      Integrable (fun ω => smooth F m x ω * smooth F n y ω) μ :=
    ((continuous_smooth hf m x).mul (continuous_smooth hf n y)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [gram, layer, sub_mul, integral_sub (hi _ _ _ _) (hi _ _ _ _)]
  simp_rw [mul_comm (smooth F j y _) (smooth F (j+1) x _),
    mul_comm (smooth F (j+1) y _) (smooth F (j+1) x _)]
  ring

variable (h : Regular μ S C r) (hC : 0 < C) (hF : F ∈ S)
  (h0 : ∀ x, (∫ ω, F (ω x) ∂μ) = 0) {i : ℕ} (hi : i ≤ k + 2) (hr : r ≤ 1 / (2 : ℝ) ^ i)

include h hC hF h0 hi hr

theorem smooth_sq_le {n : ℕ} (hn : n ≤ i) (x : T) :
    (∫ ω, smooth F n x ω ^ 2 ∂μ) ≤ (1936 * C + 2) / (2 : ℝ) ^ n := by
  have hv := h.low hC hF (hn.trans hi) x
  simp only [h0, sub_zero] at hv
  rw [add_div]
  refine hv.trans (add_le_add le_rfl ?_)
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left
    (hr.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hn)))
      zero_le_two

theorem sum_layer (s : Finset T) {j n : ℕ} (hj : j ≤ n) (hn : n ≤ i) :
    (∑ y ∈ s, ∑ x ∈ s, layer μ F j n x y ^ 2) ≤
      s.card * (720 * C * (1936 * C + 2) * (2 : ℝ) ^ j) := by
  refine (Finset.sum_le_card_nsmul _ _ _ (fun y _ => ?_)).trans_eq (nsmul_eq_mul _ _)
  have hv := smooth_sq_le h hC hF h0 hi hr hn y
  have hw := hv.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ one_le_two hj))
  refine (layer_square h hC hF s j (continuous_smooth (h.continuous F hF) n y)).trans
    ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq ?_)
  field_simp

theorem sum_gram_diff (s : Finset T) {j : ℕ} (hj : j < i) :
    (∑ x ∈ s, ∑ y ∈ s, (gram μ F j x y - gram μ F (j+1) x y) ^ 2) ≤
      4 * s.card * (720 * C * (1936 * C + 2) * (2 : ℝ) ^ j) := by
  have h1 := sum_layer h hC hF h0 hi hr s (le_refl j) hj.le
  have h2 := sum_layer h hC hF h0 hi hr s (Nat.le_succ j) hj
  rw [Finset.sum_comm] at h1
  have hv (x y : T) : (gram μ F j x y - gram μ F (j+1) x y) ^ 2 ≤
      2 * layer μ F j j x y ^ 2 + 2 * layer μ F j (j+1) y x ^ 2 := by
    rw [gram_diff (h.continuous F hF)]
    nlinarith only [sq_nonneg (layer μ F j j x y - layer μ F j (j+1) y x)]
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hv x y).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [h1, h2]

theorem telescope_gram (s : Finset T) {j : ℕ} (hj : j ≤ i) :
    (∑ x ∈ s, ∑ y ∈ s, (gram μ F 0 x y - gram μ F j x y) ^ 2) ≤
      24 * s.card * (720 * C * (1936 * C + 2) * (2 : ℝ) ^ j) := by
  induction j with
  | zero =>
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
    positivity
  | succ j ih =>
    have hv (x y : T) : (gram μ F 0 x y - gram μ F (j+1) x y) ^ 2 ≤
        3 / 2 * (gram μ F 0 x y - gram μ F j x y) ^ 2 +
        3 * (gram μ F j x y - gram μ F (j+1) x y) ^ 2 := by
      nlinarith only [sq_nonneg (gram μ F 0 x y - gram μ F j x y -
        2 * (gram μ F j x y - gram μ F (j+1) x y))]
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hv x y).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, pow_succ (2 : ℝ) j]
    linarith only [ih (Nat.le_of_succ_le hj), sum_gram_diff h hC hF h0 hi hr s hj]

theorem sum_gram_le (s : Finset T) (hs : (s.card : ℝ) = ((2 : ℝ) ^ i)^3) :
    (∑ x ∈ s, ∑ y ∈ s, gram μ F 0 x y ^ 2) ≤
      (48 * (720 * C * (1936 * C + 2)) + 2 * (1936 * C + 2)^2) * ((2 : ℝ)^i)^4 := by
  have hv (x y : T) : gram μ F 0 x y ^ 2 ≤ 2 * (gram μ F 0 x y - gram μ F i x y) ^ 2 +
      2 * ((1936 * C + 2) / (2 : ℝ)^i)^2 := by
    have hc := continuous_smooth (k := k) (h.continuous F hF) i
    have hh : gram μ F i x y ^ 2 ≤ ((1936 * C + 2) / (2 : ℝ)^i)^2 := by
      rw [sq ((1936 * C + 2) / _)]
      exact (Large.Cylinder.sq_integral_mul_le (ρ := μ) (hc x) (hc y)).trans
        (mul_le_mul (smooth_sq_le h hC hF h0 hi hr le_rfl x)
          (smooth_sq_le h hC hF h0 hi hr le_rfl y) (integral_nonneg fun _ => sq_nonneg _)
          (by positivity))
    nlinarith only [hh, sq_nonneg (gram μ F 0 x y - 2 * gram μ F i x y)]
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hv x y).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (telescope_gram h hC hF h0 hi hr s le_rfl)
    zero_le_two) le_rfl).trans_eq ?_
  rw [hs]
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Group
end
