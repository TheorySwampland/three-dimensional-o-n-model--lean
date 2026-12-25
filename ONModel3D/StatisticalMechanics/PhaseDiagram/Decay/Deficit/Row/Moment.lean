module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Rank
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Lambda
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Product

/-! The moments of the square function on the side of the columns, slow/far.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Finset Matrix

section Layer

variable {n : Type} [Fintype n]

/-- One value against its layers. -/
theorem sq_le_layer (h : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) (h0 : x ≤ h 0) (A : ℕ) :
    x^2 ≤ h A ^ 2 + ∑ a ∈ range A, if h (a+1) < x then h a ^ 2 else 0 := by
  induction A with
  | zero => simpa using pow_le_pow_left₀ hx h0 2
  | succ A ih =>
    have h₁ : 0 ≤ ∑ a ∈ range A, if h (a+1) < x then h a ^ 2 else 0 :=
      sum_nonneg fun a _ => by split_ifs <;> positivity
    rw [sum_range_succ]
    split_ifs with h₂
    · nlinarith [sq_nonneg (h (A+1))]
    · have h₃ := pow_le_pow_left₀ hx (not_lt.mp h₂) 2
      linarith

/-- The square sum of values with few large ones. -/
theorem sum_sq_le_layer (h : ℕ → ℝ) (μ : n → ℝ) (hμ : ∀ c, 0 ≤ μ c) (A : ℕ)
    (hc : ∀ a ≤ A, #{c | h a < μ c} < 2^a) :
    ∑ c, μ c ^ 2 ≤ Fintype.card n * h A ^ 2 + ∑ a ∈ range A, 2^(a+1) * h a ^ 2 := by
  have h0 (c : n) : μ c ≤ h 0 := by
    have h₁ := hc 0 (Nat.zero_le _)
    rw [pow_zero,Nat.lt_one_iff,card_eq_zero,filter_eq_empty_iff] at h₁
    exact not_lt.mp (h₁ (mem_univ c))
  refine (sum_le_sum fun c _ => sq_le_layer h (hμ c) (h0 c) A).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_comm]
  refine add_le_add le_rfl (sum_le_sum fun a ha => ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast (hc (a+1) (mem_range.mp ha)).le

end Layer

theorem root_total {R C : Type} [Fintype R] [Fintype C] [DecidableEq C] (M : Matrix R C ℝ) :
    √(total M) = Schatten.norm 2 M := by
  rw [total,← Schatten.norm_two_sq,Real.sqrt_sq (Schatten.norm_nonneg _ _)]

/-- The rank bound for all ranks gives the square sum. -/
theorem height_sum {ζ : ℝ} (hζ : 0 < ζ) : ∃ B > 0, ∀ {n : Type} [Fintype n] (μ : n → ℝ) (C₁ d : ℝ)
    (i₀ : ℕ), (∀ c, 0 ≤ μ c) → 0 ≤ C₁ → 0 ≤ d →
    (∀ a ≤ Fintype.card n, #{c | height C₁ ζ d i₀ a < μ c} < 2^a) →
    √(∑ c, μ c ^ 2) ≤ B * C₁ * ((2:ℝ)^i₀)^(-(ζ/4000)) * d := by
  let q : ℝ := 2^(-(ζ/2000))
  have hq : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq2 : 0 < 1 - q := by linarith
  refine ⟨√(1 + 2/(1-q)),by positivity,fun {n} _ μ C₁ d i₀ hμ hC hd hc => ?_⟩
  have hh (a : ℕ) : 2^a * height C₁ ζ d i₀ a ^ 2 ≤ C₁^2 * d^2 * q^i₀ * q^a := by
    have h₁ : ((2:ℝ)^a) * (((2:ℝ)^a)^(-(1/2):ℝ))^2 = 1 := by
      rw [← Real.rpow_natCast (((2:ℝ)^a)^(-(1/2):ℝ)),← Real.rpow_mul (by positivity)]
      norm_num
      rw [Real.rpow_neg_one,mul_inv_cancel₀ (by positivity)]
    have h₂ : (((2:ℝ)^(max a i₀))^(-(ζ/2000)))^2 ≤ q^i₀ * q^a := by
      have h₃ : ((2:ℝ)^(max a i₀))^(-(ζ/2000)) = q^(max a i₀) := by
        rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num),mul_comm]
      rw [h₃,← pow_mul,← pow_add]
      exact pow_le_pow_of_le_one hq.le hq1.le (by omega)
    rw [height]
    calc 2^a * (C₁ * d * (((2:ℝ)^a)^(-(1/2):ℝ) * ((2:ℝ)^(max a i₀))^(-(ζ/2000))))^2 =
        C₁^2 * d^2 * (((2:ℝ)^a) * (((2:ℝ)^a)^(-(1/2):ℝ))^2) * (((2:ℝ)^(max a i₀))^(-(ζ/2000)))^2 := by ring
      _ ≤ C₁^2 * d^2 * 1 * (q^i₀ * q^a) := by
          rw [h₁]
          exact mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by ring
  have h₁ := sum_sq_le_layer (height C₁ ζ d i₀) μ hμ (Fintype.card n) hc
  have h₂ : (Fintype.card n : ℝ) * height C₁ ζ d i₀ (Fintype.card n) ^ 2 ≤ C₁^2 * d^2 * q^i₀ := by
    have h₃ : (Fintype.card n : ℝ) ≤ 2^(Fintype.card n) := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    refine (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)).trans ((hh _).trans ?_)
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq.le hq1.le)
  have h₃ : ∑ a ∈ range (Fintype.card n), 2^(a+1) * height C₁ ζ d i₀ a ^ 2 ≤
      C₁^2 * d^2 * q^i₀ * (2/(1-q)) := by
    have h₄ : ∑ a ∈ range (Fintype.card n), q^a ≤ 1/(1-q) := by
      rw [geom_sum_eq hq1.ne,← neg_div_neg_eq,neg_sub,neg_sub]
      refine div_le_div_of_nonneg_right ?_ hq2.le
      linarith [pow_nonneg hq.le (Fintype.card n)]
    calc _ ≤ ∑ a ∈ range (Fintype.card n), 2 * (C₁^2 * d^2 * q^i₀ * q^a) :=
          sum_le_sum fun a _ => by
            have := hh a
            rw [pow_succ]
            linarith
      _ = 2 * (C₁^2 * d^2 * q^i₀) * ∑ a ∈ range (Fintype.card n), q^a := by
          rw [mul_sum]
          exact sum_congr rfl fun a _ => by ring
      _ ≤ 2 * (C₁^2 * d^2 * q^i₀) * (1/(1-q)) := mul_le_mul_of_nonneg_left h₄ (by positivity)
      _ = _ := by ring
  refine Real.sqrt_le_iff.mpr ⟨by positivity,h₁.trans ((add_le_add h₂ h₃).trans_eq ?_)⟩
  have h₄ : (((2:ℝ)^i₀)^(-(ζ/4000)))^2 = q^i₀ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),← Real.rpow_natCast,← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num),← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw [mul_pow,mul_pow,mul_pow,h₄,Real.sq_sqrt (by positivity)]
  ring

/-- The sum of the exceptional probabilities over all ranks. -/
theorem rank_sum_le (i₀ A : ℕ) : ∑ a ∈ range A, ((2:ℝ)^(max a i₀))^(-1:ℝ) ≤
    4 * ((1:ℝ)/2)^((i₀:ℝ)/2) := by
  let r : ℝ := (1/2)^((1:ℝ)/2)
  have hr : 0 < r := by positivity
  have hr2 : r^2 = 1/2 := by
    simp only [r]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
    norm_num
  have hr1 : r ≤ 3/4 := by nlinarith
  have h₁ (a : ℕ) : ((2:ℝ)^(max a i₀))^(-1:ℝ) ≤ r^i₀ * r^a := by
    rw [Real.rpow_neg_one,← inv_pow,← one_div,← hr2,← pow_mul,← pow_add]
    exact pow_le_pow_of_le_one hr.le (by linarith) (by omega)
  have h₂ : ((1:ℝ)/2)^((i₀:ℝ)/2) = r^i₀ := by
    simp only [r]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [h₂]
  refine (sum_le_sum fun a _ => h₁ a).trans ?_
  rw [← mul_sum,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [geom_sum_eq (by linarith),← neg_div_neg_eq,neg_sub,neg_sub,div_le_iff₀ (by linarith)]
  linarith [pow_nonneg hr.le A]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
