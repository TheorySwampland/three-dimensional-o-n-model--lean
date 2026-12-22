module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The radial scale of growth/cone.md (2). Both ratio bounds are weak.
In particular the scale may remain bounded at infinity when the inverse
kernel has a positive constant term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone

open Filter Set
open scoped Topology

/-- Only the two non-strict bounds from the Stieltjes representation. -/
structure Scale (Φ : ℝ → ℝ) : Prop where
  pos : ∀ ⦃t⦄, 0 < t → 0 < Φ t
  ratio : ∀ ⦃l t⦄, 0 < l → l ≤ t → (l / t)^2 ≤ Φ l / Φ t ∧ Φ l / Φ t ≤ 1

/-- The weight of the actual landing radius, extended constantly beyond one. -/
def weight (Φ : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  (min t 1) ^ (-ξ) * Real.sqrt (Φ (min t 1))

variable {Φ : ℝ → ℝ} {l t D B ξ : ℝ}

theorem Scale.mono (h : Scale Φ) (hl : 0 < l) (hlt : l ≤ t) : Φ l ≤ Φ t := by
  simpa only [one_mul] using (div_le_iff₀ (h.pos (hl.trans_le hlt))).mp
    (h.ratio hl hlt).2

theorem Scale.lower (h : Scale Φ) (hl : 0 < l) (hlt : l ≤ t) :
    (l / t)^2 * Φ t ≤ Φ l :=
  (le_div_iff₀ (h.pos (hl.trans_le hlt))).mp (h.ratio hl hlt).1

theorem Scale.upper (h : Scale Φ) (hl : 0 < l) (hlt : l ≤ t) :
    Φ t ≤ (t / l)^2 * Φ l := by
  have ht := hl.trans_le hlt
  have hh := h.lower hl hlt
  field_simp at hh ⊢
  exact hh

theorem Scale.step (h : Scale Φ) (hl : 0 < l) (hB : 1 ≤ B) :
    Φ (B * l) ≤ B^2 * Φ l := by
  simpa only [mul_div_cancel_right₀ _ hl.ne'] using h.upper hl (le_mul_of_one_le_left hl.le hB)

theorem Scale.sqrt_step (h : Scale Φ) (hl : 0 < l) (hB : 1 ≤ B) :
    Real.sqrt (Φ (B * l)) ≤ B * Real.sqrt (Φ l) := by
  have hb := zero_le_one.trans hB
  simpa only [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hb] using
    Real.sqrt_le_sqrt (h.step hl hB)

/-- This avoids assuming a strictly monotone inverse in the overshoot integral. -/
theorem Scale.continuousOn (h : Scale Φ) : ContinuousOn Φ (Ioi 0) := by
  intro t ht
  change 0 < t at ht
  have hf : Continuous (fun u : ℝ => (u / t)^2 * Φ t) :=
    ((continuous_id.div_const _).pow _).mul continuous_const
  have ht' : (t / t)^2 * Φ t = Φ t := by simp [ht.ne']
  have hf' : Tendsto (fun u : ℝ => (u / t)^2 * Φ t) (𝓝[Ioi 0] t) (𝓝 (Φ t)) :=
    by simpa only [ContinuousWithinAt, ht'] using (hf.continuousWithinAt (x := t) (s := Ioi 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto _ _ (𝓝 (Φ t)) from (min_self _ : min (Φ t) (Φ t) = Φ t) ▸
      hf'.min tendsto_const_nhds)
    (show Tendsto _ _ (𝓝 (Φ t)) from (max_self _ : max (Φ t) (Φ t) = Φ t) ▸
      hf'.max tendsto_const_nhds)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    rcases le_total u t with hut | htu
    · exact min_le_of_left_le (h.lower hu hut)
    · exact min_le_of_right_le (h.mono ht htu)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    rcases le_total u t with hut | htu
    · exact le_max_of_le_right (h.mono hu hut)
    · exact le_max_of_le_left (h.upper ht htu)

theorem weight_of_le (Φ : ℝ → ℝ) (ξ : ℝ) (ht : t ≤ 1) :
    weight Φ ξ t = t ^ (-ξ) * Real.sqrt (Φ t) := by
  rw [weight, min_eq_left ht]

theorem weight_of_one_le (Φ : ℝ → ℝ) (ξ : ℝ) (ht : 1 ≤ t) :
    weight Φ ξ t = Real.sqrt (Φ 1) := by
  rw [weight, min_eq_right ht, Real.one_rpow, one_mul]

theorem Scale.weight_pos (h : Scale Φ) (ht : 0 < t) (ξ : ℝ) : 0 < weight Φ ξ t :=
  mul_pos (Real.rpow_pos_of_pos (lt_min ht zero_lt_one) _)
    (Real.sqrt_pos.mpr (h.pos (lt_min ht zero_lt_one)))

theorem Scale.weight_upper (h : Scale Φ) (hξ : 0 ≤ ξ) (hD : 0 < D) (hD' : D ≤ 1)
    (ht : D ≤ t) : weight Φ ξ t ≤ D ^ (-ξ) * Real.sqrt (Φ t) := by
  have hm := le_min ht hD'
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hD hm (neg_nonpos.mpr hξ))
    (Real.sqrt_le_sqrt (h.mono (hD.trans_le hm) (min_le_left _ _)))
    (Real.sqrt_nonneg _) (Real.rpow_nonneg hD.le _)

theorem Scale.sqrt_le_weight (hξ : 0 ≤ ξ) (ht : 0 < t) (ht' : t ≤ 1) (Φ : ℝ → ℝ) :
    Real.sqrt (Φ t) ≤ weight Φ ξ t := by
  have hp := Real.rpow_le_rpow_of_nonpos ht ht' (neg_nonpos.mpr hξ)
  rw [Real.one_rpow] at hp
  rw [weight_of_le Φ ξ ht']
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hp

/-- A terminal step has a uniformly positive weight even after a long jump. -/
theorem Scale.terminal (h : Scale Φ) (hξ : 0 ≤ ξ) (hB : 1 ≤ B) (ht : 1 / B ≤ t) :
    Real.sqrt (Φ 1) / B ≤ weight Φ ξ t := by
  have hb := zero_lt_one.trans_le hB
  have hm := le_min ht (one_div_le_one_div_of_le zero_lt_one hB |>.trans (le_of_eq (one_div_one)))
  have hu := lt_of_lt_of_le (one_div_pos.mpr hb) hm
  have hw : Real.sqrt (Φ (min t 1)) ≤ weight Φ ξ t := by
    simpa only [weight, min_assoc, min_self] using
      Scale.sqrt_le_weight hξ hu (min_le_right t 1) Φ
  refine le_trans ?_ hw
  rw [div_le_iff₀ hb, mul_comm]
  have hstep := h.sqrt_step hu hB
  exact (Real.sqrt_le_sqrt (h.mono zero_lt_one (by
    rw [mul_comm]
    exact (div_le_iff₀ hb).mp hm))).trans hstep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone
end
