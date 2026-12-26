module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Sum
import Mathlib.Tactic.Ring

/-! Sum the one-box lower bound over the marked sites of the other
box. Fixing the error before either radius gives a common cutoff for
the two independent choices of scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box

open NonGaussian Scaling.Collision Split Triple Filter
open Fusion (Slope)

variable {ν : State} {ρ : Slope} {H K : ℝ}

theorem two (hν : IsFreeBoundaryState betaChi ν) (hr : Ready ρ ν H K)
    (ht : Transfer ρ ν K) (ho : One ρ ν H) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ i k j : ℕ, N ≤ i → N ≤ k → i+8 ≤ j → k+8 ≤ j →
      Record ρ ν H i → Record ρ ν H k → ∀ s : Site, Span j s →
      c * (vol i)^2 * (vol k)^2 * cost ν i k j ≤ sample ν i k s := by
  obtain ⟨c,hc,hOne⟩ := ho
  obtain ⟨δ,hδ,hTransfer⟩ := ht
  let ε := δ * c / (2 * 343^2)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hC,hPay⟩ := hTransfer ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hPay.and hOne)
  refine ⟨(δ*c/2)/C,N,by positivity,?_⟩
  intro i k j hi hk hij hkj hri hrk s hs
  obtain ⟨Y,hY⟩ := (hN i hi).1
  have hd : δ * vol i * (c * (vol k)^2 * single ν k j) ≤
      ∑ y ∈ Y, window ν k (y-s) (y-s) := by
    have hx := single_pos hν k j
    refine (mul_le_mul_of_nonneg_right hY.1
      (by positivity : 0 ≤ c * (vol k)^2 * single ν k j)).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun _ hy => (hN k hk).2 hrk j hkj _ (away hij hs (hY.2.1 hy))
  have hi' := rate_pos hν i
  have hs' : rate ν i * cost ν i k j = single ν k j := by
    unfold cost single
    rw [← mul_div_assoc,mul_div_cancel₀ _ hi'.ne']
  have hx := cost_pos hν i k j
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀' hC]
  apply le_of_add_le_add_right (a := (343 * vol k)^2 * (ε * (vol i)^2 * cost ν i k j))
  apply (mul_le_mul_iff_right₀ hi').mp
  calc
    _ = vol i * (δ * vol i * (c * (vol k)^2 * single ν k j)) := by
      rw [← hs']; unfold ε; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hd (vol_pos i).le).trans (sum hν hr hY hij hkj hri hs)
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (card k) 2)
        (by positivity : 0 ≤ ε * (vol i)^2 * cost ν i k j)) _) hi'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box
