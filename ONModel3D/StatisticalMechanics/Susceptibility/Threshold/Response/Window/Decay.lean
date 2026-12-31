module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Window.Move
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Detection
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance.Result

/-! A single countable family of uniform boxes detects all bounded
magnetic windows of any fixed degree. The enlarged box is chosen
before the thermal estimate. The local cosine, its loss exponent and
the support multiplier are arbitrary at the selected temperature. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Window

open Filter PhaseDiagram Synchronous QuantumFieldTheory.SpinField
open NonGaussian.Threshold (beta_pos)
open scoped Topology

variable {b β ρ : ℝ} [NonGaussian.IsBoundaryPhase β] {p : XY.Charge Site}

private theorem small (h : Regular family b β) (hb : 0 ≤ b)
    (hp : ∀ z : Circle, p (fun _ => z) = 1) (d k : ℕ) (hρ : ρ < 3) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, cov (XY.freeState β) (uniform d (2^n) k) (cosine p) <
      ε * ((2:ℝ)^n)^(-ρ) * scale β (2^n) k := by
  have hβ := beta_pos (β := β)
  obtain ⟨L, hL⟩ := Enhance.neutral hβ p hp
  let M := max ((size (d+1)^2)^k) ((k.factorial:ℝ) * (size (d+1) * spread (d+1))^k)
  let c := min ε 1
  have hc : 0 < c := lt_min hε zero_lt_one
  have he := h.exclude family_test hb hβ.le hL hρ hc M (3*k) (d+1,k)
  filter_upwards [he] with n hn
  have hR : 0 < (2:ℕ)^n := by positivity
  have hA := scale_pos (β := β) hR k
  by_contra! hbig
  apply hn
  refine ⟨scale β (2^n) k, box (2^n), ?_, (uniform_aligned (d+1) k hR).trans
    (le_max_left ..), (uniform_mean (β := β) (d+1) k hR).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) hA.le), ?_, ?_⟩
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using scale_lower (β := β) hR k
  · refine (mul_le_of_le_one_left (by positivity) (min_le_right ..)).trans ?_
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using card_lower (2^n)
  · intro x hx
    refine le_trans ?_ (hbig.trans (translated hβ.le p d k hx))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)) hA.le

/-- In susceptibility units the covariance with every fixed neutral
cosine is little-o of every inverse power strictly below three. -/
theorem decay (h : Regular family b β) (hb : 0 ≤ b)
    (hp : ∀ z : Circle, p (fun _ => z) = 1) (d k : ℕ) (hρ : ρ < 3) :
    Tendsto (fun n : ℕ => ((2:ℝ)^n)^ρ *
      (cov (XY.freeState β) (uniform d (2^n) k) (cosine p) / scale β (2^n) k))
      atTop (𝓝 0) := by
  have hβ := (beta_pos (β := β)).le
  refine tendsto_order.mpr ⟨fun ε he => Eventually.of_forall fun n => he.trans_le ?_,
    fun ε he => ?_⟩
  · have hu := scale_pos (β := β) (by positivity : 0 < (2:ℕ)^n) k
    rw [uniform_cov]
    exact mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by unfold factor; positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => entry_nonneg hβ _ _ _)) hu.le)
  · filter_upwards [small h hb hp d k hρ he] with n hn
    have hu := scale_pos (β := β) (by positivity : 0 < (2:ℕ)^n) k
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← div_lt_iff₀ hu] at hn
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hn

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Window
