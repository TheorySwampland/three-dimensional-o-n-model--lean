module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum the prices of all subtable sizes and include the active-center expense. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price

open Finset Filter StatisticalMechanics PhaseDiagram.Decay.Radial
open scoped BigOperators Topology

theorem summed_rows {J : Type} [DecidableEq J] (S : Finset Site) (U : Finset J)
    {X c ρ b : ℝ} (hX : 1 ≤ X) (hc : 1 ≤ c) (hρ : 0 ≤ ρ) (hρ' : 2*ρ < 3) (hb : 0 ≤ b)
    (hS : ∀ p ∈ S, ∀ q ∈ S, (rad (q-p) : ℝ) ≤ c*X)
    (B : Site × J → ℝ) (hB₀ : ∀ i, 0 ≤ B i) (hB : ∀ i ∈ S ×ˢ U, B i ≤ b)
    (hSmall : 8*Real.exp 1*(rowConstant c ρ * U.card * X^3 * b) ≤ 1/2) :
    (∑ T ∈ (S ×ˢ U).powerset.erase ∅,
      ∏ i ∈ T, B i * (1 + ∑ j ∈ T.erase i, kernel X ρ i.1 j.1)) ≤
        16*Real.exp 1*(rowConstant c ρ * U.card * X^3 * b) := by
  rcases S.eq_empty_or_nonempty with h | ⟨q,hq⟩
  · subst S
    simp only [empty_product, powerset_empty, erase_singleton, sum_empty]
    have hsc := shellConstant_one hρ'
    have hrow : 0 ≤ rowConstant c ρ := by unfold rowConstant; positivity
    positivity
  · exact total (S ×ˢ U) (fun i j => kernel_nonneg (zero_le_one.trans hX) ρ i.1 j.1)
      (fun i j => kernel_symm X ρ i.1 j.1) hB₀
      (weighted_rows S U q hX hc hρ hρ' hb (fun p hp => hS p hp q hq) B hB).1
      (fun j hj => (weighted_rows S U j.1 hX hc hρ hρ' hb
        (fun p hp => hS p hp j.1 (mem_product.mp hj).1) B hB).2) hSmall

theorem active_total {J : Type} [DecidableEq J] (S : Finset Site) (U : Finset J)
    {N z c ρ b e v η : ℝ} (hN : 1 < N) (hz : 0 ≤ z)
    (hc : 1 ≤ c) (hρ : 0 ≤ ρ) (hρ' : 2*ρ < 3) (hb : 0 ≤ b)
    (hS : ∀ p ∈ S, ∀ q ∈ S, (rad (q-p) : ℝ) ≤ c*N^z)
    (B : Site × J → ℝ) (hB₀ : ∀ i, 0 ≤ B i) (hB : ∀ i ∈ S ×ˢ U, B i ≤ b*N^e)
    (hSmall : 8*Real.exp 1*(rowConstant c ρ * U.card * b * N^(3*z+e)) ≤ 1/2)
    (hGap : v + 3*z + e ≤ -η) :
    N^v * (∑ T ∈ (S ×ˢ U).powerset.erase ∅,
      ∏ i ∈ T, B i * (1 + ∑ j ∈ T.erase i, kernel (N^z) ρ i.1 j.1)) ≤
      (16*Real.exp 1*rowConstant c ρ * U.card * b) * N^(-η) := by
  have hn := zero_lt_one.trans hN
  have heq : rowConstant c ρ * U.card * (N^z)^3 * (b*N^e) =
      rowConstant c ρ * U.card * b * N^(3*z+e) := by
    rw [← Real.rpow_mul_natCast hn.le, Real.rpow_add hn, mul_comm (3:ℝ) z]
    ring
  have h := summed_rows S U (Real.one_le_rpow hN.le hz) hc hρ hρ' (by positivity)
    hS B hB₀ hB (by rwa [heq])
  rw [heq] at h
  have hsc := shellConstant_one hρ'
  have hrow : 0 ≤ rowConstant c ρ := by unfold rowConstant; positivity
  calc
    _ ≤ N^v * (16*Real.exp 1*(rowConstant c ρ * U.card * b * N^(3*z+e))) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hn.le _)
    _ = (16*Real.exp 1*rowConstant c ρ*U.card*b) * N^(v+3*z+e) := by
      rw [show v+3*z+e = v+(3*z+e) by ring, Real.rpow_add hn v (3*z+e)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN.le hGap) (by positivity)

theorem eventual_budget {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) :
    ∀ᶠ N : ℝ in atTop, 1 < N ∧ ∀ e : ℝ, e ≤ -η →
      8*Real.exp 1*A*N^e ≤ 1/2 := by
  have h := (tendsto_rpow_neg_atTop hη).const_mul (8*Real.exp 1*A)
  have hsmall : ∀ᶠ N : ℝ in atTop, 8*Real.exp 1*A*N^(-η) < 1/2 := by
    have hm : (Set.Iio (1/2 : ℝ)) ∈ 𝓝 (8*Real.exp 1*A*0) := by
      simp only [mul_zero]
      exact Iio_mem_nhds (by norm_num)
    exact h.eventually hm
  filter_upwards [eventually_gt_atTop (1:ℝ), hsmall] with N hN hsmall
  exact ⟨hN, fun _ he => (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN.le he) (by positivity)).trans hsmall.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price
end
