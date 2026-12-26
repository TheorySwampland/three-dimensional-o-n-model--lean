module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail.Pendant
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor.Result
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule.Limit
import Mathlib.Tactic

/-! First-sweep lower tail of the second harmonic, center/sequence.md,
second starting rule. Conditioning at a site may use an adaptive
subrecord of the independent readings at the other sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail

open Filter MeasureTheory LeeYang PhaseDiagram Moderate
open Record (lattice readings reading outcomeLaw Outcome)
open Five.Harmonic (second continuous_second)
open scoped Topology

variable {N : ℕ+} {a b : Fin N} {β s h u α : ℝ} {k : ℕ}
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

private theorem margins (B : ℝ) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ u ≤ 1/8 ∧ u ^ (4.01:ℝ) ≤ u ^ 4 / 64 ∧
      8 * Real.exp 4 * u ^ (16:ℝ) ≤ u ^ 4 / 64 ∧ B * u ^ (0.01:ℝ) ≤ 1 := by
  have h₁ := Five.Schedule.pow_zero (by norm_num : (0:ℝ) < 0.01)
  have h₂ := (Five.Schedule.pow_zero (by norm_num : (0:ℝ) < 12)).const_mul (8 * Real.exp 4)
  have h₃ := h₁.const_mul B
  simp only [mul_zero] at h₂ h₃
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ u in 𝓝[>] (0:ℝ), u ≤ 1/8 from
      (eventually_le_nhds (by norm_num : (0:ℝ) < 1 / 8)).filter_mono nhdsWithin_le_nhds),
    h₁.eventually_le_const (by norm_num : (0:ℝ) < 1 / 64),
    h₂.eventually_le_const (by norm_num : (0:ℝ) < 1 / 64),
    h₃.eventually_le_const one_pos] with u hu hu' h₁ h₂ h₃
  change 0 < u at hu
  refine ⟨hu, hu', ?_, ?_, h₃⟩
  · have hx : u ^ (4.01:ℝ) = u ^ (0.01:ℝ) * u ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hu]
      norm_num
    rw [hx]
    linarith only [mul_le_mul_of_nonneg_right h₁ (pow_pos hu 4).le]
  · have hx : u ^ (16:ℝ) = u ^ (12:ℝ) * u ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hu]
      norm_num
    rw [hx]
    linarith only [mul_le_mul_of_nonneg_right h₂ (pow_pos hu 4).le]

theorem tail (hN : 8 ≤ N.val) (hβ : 0 < β) (hab : a ≠ b) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, ∀ s h, Pressure.Window β a b k u s h →
      ∀ α ∈ Set.Icc (1.72 : ℝ) 2, level β a b k s h ≤ 2 * u ^ α →
      ∀ (i : DyadicTorus k) (R : (DyadicTorus k → Bool) → _ → Finset (Vertex (DyadicTorus k))),
      Reads a b R → (∀ ω τ, .inr i ∉ R ω τ) →
      let H := dyadicAction β a b k s h
      ∑ ω, coin (u ^ (8.8 + 2 * α)) ω * mean H (fun τ =>
        if look hab H (fun η => (η (.inr i)).val a ^ 2 - (η (.inr i)).val b ^ 2) (R ω τ) τ <
          u ^ (4.01 : ℝ) then 1 else 0) ≤ u ^ (2 * α - 3.36) := by
  obtain ⟨A, hA, hcmp⟩ := Factor.covariance_second_le hN hβ hab
  obtain ⟨B, _, hg⟩ := gain_second hab hβ hA hcmp
  let L := 1024 * Moderate.Pressure.planeRatio N ^ 2
  filter_upwards [margins (L * B)] with u hu
  obtain ⟨hu, hu', ht, he, hL⟩ := hu
  filter_upwards [hg hu hu'] with k hk s h w α ha hm i R hR hi H
  have hp := Real.rpow_pos_of_pos hu (8.8 + 2 * α)
  have hp' := Real.rpow_le_one hu.le w.small
    (show 0 ≤ 8.8 + 2 * α by linarith only [ha.1])
  have hs : 4 * Real.exp 4 * (h+s) ≤ u ^ 4 / 64 := by
    refine (mul_le_mul_of_nonneg_left (add_le_add (w.hle hu') w.width_le)
      (by positivity : 0 ≤ 4 * Real.exp 4)).trans ?_
    linarith only [he]
  apply le_of_mul_le_mul_left _ (pow_pos hu 8)
  refine (tail_of_gain hab w ht hs hR hi hp.le hp' (hk w ha hm)).trans ?_
  calc
    _ = L * B * u ^ (0.01:ℝ) * (u ^ 8 * u ^ (2 * α - 3.36)) := by
      rw [mul_assoc (L * B), ← Real.rpow_natCast u 8, ← Real.rpow_add hu, ← Real.rpow_add hu]
      rw [show 0.01 + ((8:ℕ) + (2 * α - 3.36) : ℝ) = 4.65 + 2 * α by push_cast; ring]
      exact (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hL

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail
end
