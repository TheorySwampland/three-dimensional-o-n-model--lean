module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Eval

/-! The sum is finite at fixed charge. A principal filter on the moving
choices keeps the same radius threshold for every admissible choice,
even if it depends on the remote radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter
open scoped Topology

theorem tendsto_sum {ι : Type*} {L : Filter ι} (Δ : ℝ) (k : ℕ)
    {a b : ℕ → ι → ℝ} {A B : ℕ → ℝ}
    (ha : ∀ j, Tendsto (a j) L (𝓝 (A j))) (hb : ∀ j, Tendsto (b j) L (𝓝 (B j))) :
    Tendsto (fun i => sum Δ (fun j => a j i) (fun j => b j i) k) L (𝓝 (sum Δ A B k)) := by
  unfold sum
  refine Tendsto.div_const (Tendsto.const_mul _ (tendsto_finsetSum _ fun j _ => ?_)) _
  exact ((ha j).const_mul _).mul (hb (k-j))

theorem sum_close_of {ι : Type*} {D : ι → Prop} (Δ : ℝ) (k : ℕ)
    {f : ℕ → ℝ → ι → ℝ} {g : ℕ → ℝ → ℝ} {A B : ℕ → ℝ}
    (hf : ∀ j, ∀ {δ : ℝ}, 0 < δ → ∀ᶠ r : ℝ in atTop, ∀ {p}, D p → |f j r p - A j| ≤ δ)
    (hg : ∀ j, Tendsto (g j) atTop (𝓝 (B j))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ {p}, D p →
      |sum Δ (fun j => f j r p) (fun j => g j r) k - sum Δ A B k| ≤ ε := by
  let L := (atTop : Filter ℝ).curry (principal {p | D p})
  have hl : Tendsto Prod.fst L atTop := tendsto_fst.mono_left curry_le_prod
  have h₁ (j : ℕ) : Tendsto (fun x : ℝ × ι => f j x.1 x.2) L (𝓝 (A j)) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => eventually_curry_iff.mpr ?_
    filter_upwards [hf j (half_pos hδ)] with r hr
    refine eventually_principal.mpr fun p hp => ?_
    rw [Real.dist_eq]
    exact (hr hp).trans_lt (half_lt_self hδ)
  have h₂ (j : ℕ) : Tendsto (fun x : ℝ × ι => g j x.1) L (𝓝 (B j)) := (hg j).comp hl
  have hs := tendsto_sum Δ k h₁ h₂
  filter_upwards [eventually_curry_iff.mp (Metric.tendsto_nhds.mp hs ε hε)] with r hr p hp
  exact (Real.dist_eq _ _ ▸ (eventually_principal.mp hr p hp)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
