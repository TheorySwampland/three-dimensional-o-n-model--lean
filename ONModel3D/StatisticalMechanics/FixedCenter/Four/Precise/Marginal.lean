module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Single

/-! The entropy of a fresh binary probe against the independent sparse record,
with the full marginal of the probes as reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Information Scan PhaseDiagram
open Moderate.Record (continuous_dyadicAction readings)

variable {N : ℕ+} {a b : Fin N} {k : ℕ} {hab : a ≠ b} {β s h p C l : ℝ}

def entropyConstant (C : ℝ) := physicalCost * (4 * allowance C)

theorem entropyConstant_pos (hC : 0 < C) : 0 < entropyConstant C :=
  mul_pos physicalCost_pos (mul_pos (by norm_num) (allowance_pos hC))

theorem Model.independent_bound (m : Model hab β s h (single (DyadicTorus k) p) 0 p C)
    {F : Spin N → ℝ} (hF : F ∈ readings hab) (hc : Continuous F) (hl : ∀ t, |l * F t| ≤ 1 / 2) :
    let E := priorLaw β a b k s h
    let B := (group E (continuous_signal hc) (fun _ _ => hl _)).rebase E
    let H := dyadicAction β a b k s h
    ∑ ω, coin p ω * mean H (fun τ =>
      B.entropy (record hab (continuous_dyadicAction β a b k s h) (chosen ω) τ)) ≤
        entropyConstant C * (Fintype.card (DyadicTorus k) : ℝ) * p *
          (1 + Real.log p ^ 2) * Real.sqrt (p + l ^ 2) := by
  intro E B H
  have h₁ := m.effective m.bootstrap (singleGroup E hF hc hl)
  have hV : 0 < (Fintype.card (DyadicTorus k) : ℝ) := by positivity
  rw [strength_single, info_single, inv_mul_le_iff₀ hV] at h₁
  refine h₁.trans_eq ?_
  unfold entropyConstant loss
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
