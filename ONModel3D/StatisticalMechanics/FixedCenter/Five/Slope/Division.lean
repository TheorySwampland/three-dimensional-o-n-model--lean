module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Quotient
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Series
import Mathlib.Tactic.FieldSimp

/-! Ratios of positive series. The ordinary denominator D has logarithmic
derivative m, and the shifted numerator A can be truncated before division. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open Set

local notation "U" => Set.Icc (0 : ℝ) 1

def quotient (A D : ℝ → ℝ) (x : ℝ) : ℝ := A x / D x

def rate (A A' D m : ℝ → ℝ) (x : ℝ) : ℝ := (A' x - m x * A x) / D x

variable {A A' D m : ℝ → ℝ} {B H ε : ℝ} {K : ℕ} {a : ℕ → ℝ}

theorem regular_quotient (hA : Regular A A') (hD : Regular D (fun x => m x * D x))
    (hm : ContinuousOn m U) (hp : ∀ x ∈ U, 0 < D x) :
    Regular (quotient A D) (rate A A' D m) := by
  refine ⟨(hA.slope.sub (hm.mul hA.cont)).div hD.cont (fun x hx => (hp _ hx).ne'), fun x hx => ?_⟩
  have h := hp x hx
  refine ((hA.deriv x hx).div (hD.deriv x hx) h.ne').congr_deriv ?_
  unfold rate
  field_simp

theorem quotient_bound (hD : ∀ x ∈ U, 1 ≤ D x ∧ D x ≤ B ∧ |m x * D x| ≤ B)
    (hd : Approx K ε D (fun x => m x * D x)) (ha : Approx K ε A A') :
    QuotientBound K B ε (quotient A D) (rate A A' D m) := by
  refine ⟨D, _, hD, hd, ?_⟩
  obtain ⟨P,hp,he⟩ := ha
  refine ⟨P,hp,fun x hx => ?_⟩
  have h := (one_pos.trans_le (hD _ hx).1).ne'
  have h1 : quotient A D x * D x = A x := div_mul_cancel₀ _ h
  have h2 : rate A A' D m x * D x + quotient A D x * (m x * D x) = A' x := by
    rw [rate, div_mul_cancel₀ _ h, mul_left_comm (quotient _ _ _), h1, sub_add_cancel]
  dsimp only
  rw [h1,h2]
  exact he x hx

theorem rate_eq (A D m M : ℝ → ℝ) (x : ℝ) :
    rate A (fun r => M r * A r) D m x = (M x - m x) * quotient A D x := by
  rw [rate, quotient, ← sub_mul, mul_div_assoc]

theorem expansion_cut (he : Expansion a A A') (hA : Regular A A')
    (hD : Regular D (fun x => m x * D x)) (hm : ContinuousOn m U)
    (hd : ∀ x ∈ U, 1 ≤ D x) (hK : ∀ x ∈ U, m x ≤ K)
    (hp : ∀ x ∈ U, 0 < A x) (hn : ∀ x ∈ U, 0 ≤ rate A A' D m x)
    (ht : A 1 - low a K 1 ≤ H) :
    Cut (quotient A D) (rate A A' D m)
      (quotient (low a K) D) (rate (low a K) (lowSlope a K) D m) H := by
  have hd' (x : ℝ) (hx : x ∈ U) := one_pos.trans_le (hd x hx)
  refine ⟨regular_quotient hA hD hm hd', regular_quotient (low_regular _ _) hD hm hd',
    fun x hx => div_pos (hp x hx) (hd' x hx), hn, ?_, ?_, ?_⟩
  · exact fun x hx => div_le_div_of_nonneg_right (he.low_adjusted K hx (hK x hx)) (hd' x hx).le
  · rw [quotient, quotient, low_zero, he.at_zero]
  · have h1 : (1 : ℝ) ∈ U := right_mem_Icc.mpr zero_le_one
    rw [quotient, quotient, ← sub_div]
    exact (div_le_self (sub_nonneg.mpr (he.low_le K h1)) (hd _ h1)).trans ht

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
