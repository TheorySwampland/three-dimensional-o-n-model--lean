module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable.Exchange
public import Mathlib.Analysis.Real.Sqrt

/-! The optimal weights in the exchange of a homogeneous multiaffine function give the
square roots, reconnect/exchange.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable

open Finset Filter
open scoped Topology

/-- The optimal weights in a product of two dual sums. -/
theorem root_of_weight {L : Type} (B : Finset L) {α γ : L → ℝ} {c : ℝ} (hα : ∀ b, 0 ≤ α b)
    (hγ : ∀ b, 0 ≤ γ b)
    (h : ∀ ξ : L → ℝ, (∀ b, 0 < ξ b) → c ≤ (∑ b ∈ B, γ b / ξ b) * ∑ b ∈ B, α b * ξ b) :
    √c ≤ ∑ b ∈ B, √(α b * γ b) := by
  have hs (e : ℝ) (he : 0 < e) : c ≤ (∑ b ∈ B, √((α b + e) * (γ b + e))) ^ 2 := by
    have pα (b) : 0 < α b + e := add_pos_of_nonneg_of_pos (hα b) he
    have pγ (b) : 0 < γ b + e := add_pos_of_nonneg_of_pos (hγ b) he
    let ξ b := √(γ b + e) / √(α b + e)
    have hξ (b) : 0 < ξ b := div_pos (Real.sqrt_pos.mpr (pγ b)) (Real.sqrt_pos.mpr (pα b))
    have h1 (b) : α b * ξ b ≤ √((α b + e) * (γ b + e)) := by
      refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he.le) (hξ b).le).trans_eq ?_
      rw [Real.sqrt_mul (pα b).le, ← mul_div_assoc, div_eq_iff (Real.sqrt_pos.mpr (pα b)).ne']
      nth_rw 1 [← Real.mul_self_sqrt (pα b).le]
      ring
    have h2 (b) : γ b / ξ b ≤ √((α b + e) * (γ b + e)) := by
      refine (div_le_div_of_nonneg_right (le_add_of_nonneg_right he.le) (hξ b).le).trans_eq ?_
      rw [Real.sqrt_mul (pα b).le, div_div_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr (pγ b)).ne']
      nth_rw 1 [← Real.mul_self_sqrt (pγ b).le]
      ring
    refine (h ξ hξ).trans ?_
    rw [sq]
    exact mul_le_mul (sum_le_sum fun b _ => h2 b) (sum_le_sum fun b _ => h1 b)
      (sum_nonneg fun b _ => mul_nonneg (hα b) (hξ b).le)
      (sum_nonneg fun b _ => Real.sqrt_nonneg _)
  have hl : c ≤ (∑ b ∈ B, √((α b + 0) * (γ b + 0))) ^ 2 := by
    have hc : Continuous fun e : ℝ => (∑ b ∈ B, √((α b + e) * (γ b + e))) ^ 2 := by fun_prop
    refine ge_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with e he using hs e he
  simp only [add_zero] at hl
  exact (Real.sqrt_le_sqrt hl).trans_eq (Real.sqrt_sq (sum_nonneg fun b _ => Real.sqrt_nonneg _))

variable {L : Type} [DecidableEq L] [Fintype L] {f : Finset L → ℝ} {a : L} {A : Finset L} {k : ℕ}

/-- Exchange of one variable with constant one. -/
theorem exchange_root (hf : Rayleigh f) (h0 : 0 ≤ f) (hd : ∀ S, f S ≠ 0 → S.card = k)
    (ha : a ∈ A) :
    √(f A * f Aᶜ) ≤ ∑ b ∈ Aᶜ, √(f (insert b (A.erase a)) * f (insert a (Aᶜ.erase b))) := by
  have hn : 0 ≤ ∑ b ∈ Aᶜ, √(f (insert b (A.erase a)) * f (insert a (Aᶜ.erase b))) :=
    sum_nonneg fun b _ => Real.sqrt_nonneg _
  by_cases h1 : f A = 0
  · simpa [h1] using hn
  by_cases h2 : f Aᶜ = 0
  · simpa [h2] using hn
  refine root_of_weight Aᶜ (fun b => h0 _) (fun b => h0 _) fun ξ hξ => ?_
  have h := exchange_weight hf h0 hd (hd _ h1) (hd _ h2) ha hξ ((h0 _).lt_of_ne' h2)
  have hp : 0 < ∏ l ∈ Aᶜ, ξ l := prod_pos fun l _ => hξ l
  have he : (∑ b ∈ Aᶜ, f (insert a (Aᶜ.erase b)) * ∏ l ∈ Aᶜ.erase b, ξ l) =
      (∑ b ∈ Aᶜ, f (insert a (Aᶜ.erase b)) / ξ b) * ∏ l ∈ Aᶜ, ξ l := by
    rw [sum_mul]
    refine sum_congr rfl fun b hb => ?_
    rw [← mul_prod_erase _ _ hb, ← mul_assoc, div_mul_cancel₀ _ (hξ b).ne']
  rw [he] at h
  exact le_of_mul_le_mul_right (by linarith only [h]) hp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable
end
