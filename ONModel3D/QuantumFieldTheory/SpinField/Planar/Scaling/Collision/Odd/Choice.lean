module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Error
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Choose the leakage parameter from the total dose. Once a positive
separation is fixed, every sufficiently small inner radius satisfies
both the geometric and the power separation conditions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter
open Collision.Ring (factor factor_pos factor_antitone)
open scoped Topology

theorem leak_exists (T : ℝ) (hT : 0 ≤ T) :
    ∃ η : ℝ, 0 < η ∧ η * T * Real.exp (8 * T) ≤ 1 / 4 := by
  have hp : 0 < 1 + T * Real.exp (8 * T) := by positivity
  refine ⟨(1 / 4) / (1 + T * Real.exp (8 * T)), by positivity, ?_⟩
  rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ hp]
  linarith

variable {Δ ε η : ℝ}

theorem radius_small_at (Γ : Ring.Gauge) (ht : Tendsto Γ.rate (𝓝[>] 0) atTop)
    (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 16 * r ≤ ε ∧ Γ.rate ε ≤ η * Γ.rate r ∧
      Γ.rate ε / Γ.rate r ≤ η := by
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, r < ε / 16 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin, hs, ht.eventually_ge_atTop (Γ.rate ε / η)]
    with r hr hsmall hpow
  have he := (div_le_iff₀' hη).mp hpow
  exact ⟨by linarith only [hsmall], he, (div_le_iff₀ (Γ.pos hr)).mpr he⟩

theorem radius_small (hΔ : 0 < Δ) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 16 * r ≤ ε ∧ factor Δ ε ≤ η * factor Δ r ∧
      factor Δ ε / factor Δ r ≤ η := by
  have ht : Tendsto (factor Δ) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith only [hΔ] : -2 * Δ < 0)
  exact radius_small_at (Ring.homogeneous Δ) ht hε hη

theorem exists_radius (hΔ : 0 < Δ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r ≤ ρ →
      16 * r ≤ ε ∧ factor Δ ε ≤ η * factor Δ r ∧ factor Δ ε / factor Δ r ≤ η := by
  obtain ⟨ρ, hρ, hs, hp, _⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (radius_small hΔ hε hη)).exists
  refine ⟨ρ, hρ, fun r hr h => ?_⟩
  have he := hp.trans (mul_le_mul_of_nonneg_left (factor_antitone hΔ hr h) hη.le)
  exact ⟨by linarith only [hs, h], he, (div_le_iff₀ (factor_pos Δ hr)).mpr he⟩

theorem record_radius {ν : State} {z : UnitFn} {Γ : Ring.Gauge}
    (h : Ring.Control ν z Γ) (hε : 0 < ε) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ Γ.Comparable r 16 ∧
      16 * r ≤ ε ∧ Γ.rate ε ≤ η * Γ.rate r ∧ Γ.rate ε / Γ.rate r ≤ η := by
  obtain ⟨t,ht,hs,hp,_⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (radius_small_at Γ h.small hε hη)).exists
  obtain ⟨r,hr,hm,hc⟩ := h.record (lt_min ht hδ)
  obtain ⟨hrt,hri⟩ := le_min_iff.mp hm
  have he := hp.trans (mul_le_mul_of_nonneg_left (h.anti hr hrt) hη.le)
  exact ⟨r,hr,hri,hc,by linarith only [hs,hrt],he,(div_le_iff₀ (Γ.pos hr)).mpr he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
