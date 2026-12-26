module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A qualitative form of the one-probe estimate in xy-cft/kelvin/one.md.
Adding the two signed bounds cancels the linear term in the perturbed
mass. Subtracting the two readings cancels the unperturbed reading.
The witnesses at opposite perturbations need not be related. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal

open Filter
open scoped Topology

/-- The two-sided perturbation estimate at a single point. -/
theorem tail_bound {z₀ z₁ r₀ r₁ C ε K t u : ℝ} (hK : 0 < K) (ht : 0 < t) (hu : 0 < u)
    (hp : ∃ z : ℝ, 0 ≤ z ∧ |z - z₀ - t * z₁| ≤ C * t^2 ∧
      |r₀ + t * r₁| ≤ C * t^2 + (K + (4*u)⁻¹) * z + u * ε)
    (hn : ∃ z : ℝ, 0 ≤ z ∧ |z - z₀ - (-t) * z₁| ≤ C * (-t)^2 ∧
      |r₀ + (-t) * r₁| ≤ C * (-t)^2 + (K + (4*u)⁻¹) * z + u * ε) :
    t * |r₁| ≤ C * t^2 + (K + (4*u)⁻¹) * (z₀ + C * t^2) + u * ε := by
  obtain ⟨p, _, hp, rp⟩ := hp
  obtain ⟨n, _, hn, rn⟩ := hn
  have hs : p + n ≤ 2 * (z₀ + C * t^2) := by
    linarith only [(abs_le.mp hp).2, (abs_le.mp hn).2]
  have hz := mul_le_mul_of_nonneg_left hs (show 0 ≤ K + (4*u)⁻¹ by positivity)
  rw [show t * |r₁| = |t * r₁| by rw [abs_mul, abs_of_pos ht], abs_le]
  constructor
  · linarith only [hz, (abs_le.mp rp).1, (abs_le.mp rn).2]
  · linarith only [hz, (abs_le.mp rp).2, (abs_le.mp rn).1]

/-- Choose the tail accuracy before the cutoff, then fix the two
perturbations and the cost parameter before taking the filter limit. -/
theorem tail {ι : Type*} {L : Filter ι} {z₀ z₁ r₀ r₁ : ι → ℝ} {C t₀ : ℝ}
    (hz : Tendsto z₀ L (𝓝 0)) (hC : 0 < C) (ht₀ : 0 < t₀)
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ t : ℝ, 0 < |t| → |t| ≤ t₀ → ∀ u : ℝ, 0 < u → ∀ᶠ i in L,
        ∃ z : ℝ, 0 ≤ z ∧ |z - z₀ i - t * z₁ i| ≤ C * t^2 ∧
          |r₀ i + t * r₁ i| ≤ C * t^2 + (K + (4*u)⁻¹) * z + u * ε) :
    Tendsto r₁ L (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨K, hK, hs⟩ := h (δ^2 / (4*C)) (by positivity)
  let t := min t₀ (δ / (4 * (C + K*C)))
  have ht : 0 < t := lt_min ht₀ (by positivity)
  have ht' : t ≤ t₀ := min_le_left _ _
  have hm : t * (4 * (C + K*C)) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let u := C * t / δ
  have hu : 0 < u := by unfold u; positivity
  have hy : (4*u)⁻¹ * (C * t^2) + u * (δ^2 / (4*C)) = t * δ / 2 := by
    unfold u
    field_simp
    ring
  have hp := hs t (by rwa [abs_of_pos ht]) (by rwa [abs_of_pos ht]) u hu
  have hn := hs (-t) (by rwa [abs_neg, abs_of_pos ht]) (by rwa [abs_neg, abs_of_pos ht]) u hu
  filter_upwards [hp, hn, hz.eventually_lt_const
    (show 0 < t * δ / 4 / (K + (4*u)⁻¹) by positivity)] with i hp hn hz'
  rw [Real.dist_eq, sub_zero]
  apply lt_of_mul_lt_mul_left _ ht.le
  refine (tail_bound hK ht hu hp hn).trans_lt ?_
  have hz'' := (lt_div_iff₀ (show 0 < K + (4*u)⁻¹ by positivity)).mp hz'
  linarith only [mul_le_mul_of_nonneg_left hm ht.le, hy, hz'']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal
