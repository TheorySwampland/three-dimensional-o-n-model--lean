module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift.Estimate
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Uniform speed bounds and uniform quadratic remainders from estimates
along arbitrary sequences of visits. All sequences use the same coordinates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] {x : ℕ → E} {w ε : ℕ → ℝ} {f : E → E}

/-- Test the speed estimates against constants tending to infinity.
Each sequence can initially have different constants, even at a fixed tolerance. -/
theorem of_sequences {l : Filter ℕ} [l.IsCountablyGenerated]
    (h : ∀ σ : ℕ → ℕ, Tendsto σ atTop l →
      ∃ c > (0 : ℝ), ∃ b : ℝ, Drift (map σ atTop) x w ε f c b) :
    ∃ c > (0 : ℝ), ∃ b ≥ (0 : ℝ), Drift l x w ε f c b := by
  have hspeed : ∀ᶠ z : ℝ × ℕ in atTop ×ˢ l,
      ‖x (z.2+1) - x z.2‖ ≤ z.1 * w z.2 ∧
      (2 * ε z.2 ≤ w z.2 → z.1⁻¹ * w z.2 ≤ ‖x (z.2+1) - x z.2‖) := by
    refine eventually_iff_seq_eventually.mpr fun σ hσ => ?_
    obtain ⟨c, hc, b, hd⟩ := h _ hσ.snd
    filter_upwards [eventually_map.mp hd.nonneg, eventually_map.mp hd.upper,
      eventually_map.mp hd.lower, hσ.fst.eventually_ge_atTop b,
      hσ.fst.eventually_ge_atTop c⁻¹] with n hw hu hl hb hcinv
    exact ⟨hu.trans (mul_le_mul_of_nonneg_right hb hw), fun hi =>
      (mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hc hcinv) hw).trans (hl hi)⟩
  obtain ⟨B, hB, hvel⟩ := ((eventually_gt_atTop (0 : ℝ)).and hspeed.curry).exists
  refine ⟨B⁻¹, inv_pos.mpr hB, B, hB.le, ?_, ?_, ?_, hvel.mono fun _ hi => hi.1,
    hvel.mono fun _ hi => hi.2, ?_⟩
  · apply tendsto_of_seq_tendsto
    intro σ hσ
    obtain ⟨_, _, _, hd⟩ := h σ hσ
    exact tendsto_map'_iff.mp hd.near
  · apply tendsto_of_seq_tendsto
    intro σ hσ
    obtain ⟨_, _, _, hd⟩ := h σ hσ
    exact tendsto_map'_iff.mp hd.cost
  · refine eventually_iff_seq_eventually.mpr fun σ hσ => ?_
    obtain ⟨_, _, _, hd⟩ := h σ hσ
    exact eventually_map.mp hd.nonneg
  intro η hη
  have herr : ∀ᶠ z : ℝ × ℕ in atTop ×ˢ l,
      ‖x (z.2+1) - x z.2 - f (x z.2)‖ ≤ η * ‖f (x z.2)‖ + z.1 * w z.2 ^ 2 := by
    refine eventually_iff_seq_eventually.mpr fun σ hσ => ?_
    obtain ⟨_, _, _, hd⟩ := h _ hσ.snd
    obtain ⟨C, hC⟩ := hd.error η hη
    filter_upwards [eventually_map.mp hC, hσ.fst.eventually_ge_atTop C] with n he hn
    exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (sq_nonneg _)))
  exact herr.curry.exists

/-- Visits are indexed by the initial time of the step. In particular
the observed state at the next time does not have to approach the chart. -/
theorem of_visits {X : Type*} [TopologicalSpace X] {Y : ℕ → X} {Q : X}
    [(𝓝 Q).IsCountablyGenerated]
    (h : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop → Tendsto (Y ∘ σ) atTop (𝓝 Q) →
      ∃ c > (0 : ℝ), ∃ b : ℝ, Drift (map σ atTop) x w ε f c b) :
    ∃ c > (0 : ℝ), ∃ b ≥ (0 : ℝ), Drift (atTop ⊓ comap Y (𝓝 Q)) x w ε f c b := by
  apply of_sequences
  intro σ hσ
  obtain ⟨hσ', hy⟩ := tendsto_inf.mp hσ
  exact h σ hσ' (tendsto_comap_iff.mp hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift
