module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift.Estimate
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! The compact lift may require passing to a subsequence. Apply
the drift tests with the proposed constants tending to infinity, so
even constants depending on that lift give bounds on the original visit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter
open scoped Topology

private theorem eventual_of_refinement {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {p : α → Prop} (h : ∀ σ : ℕ → α, Tendsto σ atTop l →
      ∃ τ : ℕ → ℕ, ∀ᶠ n in atTop, p (σ (τ n))) : ∀ᶠ i in l, p i := by
  by_contra he
  obtain ⟨σ, hσ, hi⟩ := exists_seq_forall_of_frequently (not_eventually.mp he)
  obtain ⟨τ, hτ⟩ := h σ hσ
  obtain ⟨n, hn⟩ := hτ.exists
  exact hi (τ n) hn

variable {E : Type*} [NormedAddCommGroup E] {l : Filter ℕ} [l.IsCountablyGenerated]
    {x : ℕ → E} {w ε : ℕ → ℝ} {f : E → E}

theorem drift_of_refinement
    (h : ∀ σ : ℕ → ℕ, Tendsto σ atTop l → ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧
      ∃ c > (0 : ℝ), ∃ b : ℝ, Drift (map (σ ∘ τ) atTop) x w ε f c b) :
    ∃ c > (0 : ℝ), ∃ b ≥ (0 : ℝ), Drift l x w ε f c b := by
  have hspeed : ∀ᶠ z : ℝ × ℕ in atTop ×ˢ l,
      ‖x (z.2+1) - x z.2‖ ≤ z.1 * w z.2 ∧
      (2 * ε z.2 ≤ w z.2 → z.1⁻¹ * w z.2 ≤ ‖x (z.2+1) - x z.2‖) := by
    refine eventual_of_refinement fun σ hσ => ?_
    obtain ⟨τ, hτ, c, hc, b, hd⟩ := h _ hσ.snd
    refine ⟨τ, ?_⟩
    filter_upwards [eventually_map.mp hd.nonneg, eventually_map.mp hd.upper,
      eventually_map.mp hd.lower, (hσ.fst.comp hτ).eventually_ge_atTop b,
      (hσ.fst.comp hτ).eventually_ge_atTop c⁻¹] with n hw hu hl hb hi
    exact ⟨hu.trans (mul_le_mul_of_nonneg_right hb hw), fun h₀ =>
      (mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hc hi) hw).trans (hl h₀)⟩
  obtain ⟨B, hB, hv⟩ := ((eventually_gt_atTop (0 : ℝ)).and hspeed.curry).exists
  refine ⟨B⁻¹, inv_pos.mpr hB, B, hB.le, ?_, ?_, ?_, hv.mono fun _ hi => hi.1,
    hv.mono fun _ hi => hi.2, ?_⟩
  · apply tendsto_of_subseq_tendsto
    intro σ hσ
    obtain ⟨τ, _, _, _, _, hd⟩ := h σ hσ
    exact ⟨τ, tendsto_map'_iff.mp hd.near⟩
  · apply tendsto_of_subseq_tendsto
    intro σ hσ
    obtain ⟨τ, _, _, _, _, hd⟩ := h σ hσ
    exact ⟨τ, tendsto_map'_iff.mp hd.cost⟩
  · refine eventual_of_refinement fun σ hσ => ?_
    obtain ⟨τ, _, _, _, _, hd⟩ := h σ hσ
    exact ⟨τ, eventually_map.mp hd.nonneg⟩
  intro η hη
  have he : ∀ᶠ z : ℝ × ℕ in atTop ×ˢ l,
      ‖x (z.2+1) - x z.2 - f (x z.2)‖ ≤ η * ‖f (x z.2)‖ + z.1 * w z.2 ^ 2 := by
    refine eventual_of_refinement fun σ hσ => ?_
    obtain ⟨τ, hτ, _, _, _, hd⟩ := h _ hσ.snd
    obtain ⟨C, hC⟩ := hd.error η hη
    refine ⟨τ, ?_⟩
    filter_upwards [eventually_map.mp hC, (hσ.fst.comp hτ).eventually_ge_atTop C] with n he hn
    exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (sq_nonneg _)))
  exact he.curry.exists

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
