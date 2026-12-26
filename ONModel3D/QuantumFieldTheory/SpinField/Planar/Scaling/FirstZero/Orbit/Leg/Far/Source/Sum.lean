module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Source.Sum

/-! Sum along an arbitrary return filter. The event in the first
coordinate must work for all allowed moving choices, so the second
coordinate uses the principal filter on those choices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision Filter
open Pole (sum tendsto_sum)
open scoped Topology

theorem sum_close_of {α ι : Type*} {J : Filter α} {D : ι → Prop} (Δ : ℝ) (k : ℕ)
    {f : ℕ → α → ι → ℝ} {g : ℕ → α → ℝ} {A B : ℕ → ℝ}
    (hf : ∀ j, ∀ {δ : ℝ}, 0 < δ → ∀ᶠ r in J, ∀ {p}, D p → |f j r p - A j| ≤ δ)
    (hg : ∀ j, Tendsto (g j) J (𝓝 (B j))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in J, ∀ {p}, D p →
      |sum Δ (fun j => f j r p) (fun j => g j r) k - sum Δ A B k| ≤ ε := by
  let L := J.curry (principal {p | D p})
  have hl : Tendsto Prod.fst L J := tendsto_fst.mono_left curry_le_prod
  have h₁ (j : ℕ) : Tendsto (fun x : α × ι => f j x.1 x.2) L (𝓝 (A j)) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => eventually_curry_iff.mpr ?_
    filter_upwards [hf j (half_pos hδ)] with r hr
    refine eventually_principal.mpr fun p hp => ?_
    rw [Real.dist_eq]
    exact (hr hp).trans_lt (half_lt_self hδ)
  have h₂ (j : ℕ) : Tendsto (fun x : α × ι => g j x.1) L (𝓝 (B j)) := (hg j).comp hl
  have hs := tendsto_sum Δ k h₁ h₂
  filter_upwards [eventually_curry_iff.mp (Metric.tendsto_nhds.mp hs ε hε)] with r hr p hp
  exact (Real.dist_eq _ _ ▸ (eventually_principal.mp hr p hp)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
