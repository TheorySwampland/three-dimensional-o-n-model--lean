module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Bound

/-! The finite-order criteria for the critical compact table. For
thermal dimensions below 11/4 one may fix the cumulant cutoff at 12.
The constants for separated predictions are chosen after the separation
multiplier, independently of the number of labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant

open Filter Forest MeasureTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M K : ℕ} {a B C : ℝ}

theorem forest (hK : 0 < K) (ha : 0 < a) (he : exponent a K < 3)
    (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hl : ∀ᶠ R in atTop, Low ν T M R K a C)
    (hp : ∀ η > (0 : ℝ), ∃ D > (0 : ℝ), ∀ᶠ R in atTop, Split ν T M R K B η a D) :
    Forest ν T M := by
  have hb : 0 < (B+2)^(2*K) := by positivity
  let η := (1/2) / (B+2)^(2*K)
  have hη : 0 < η := by unfold η; positivity
  have ht : (B+2)^(2*K) * η < 1 := by
    unfold η
    rw [mul_div_cancel₀ _ hb.ne']
    norm_num
  obtain ⟨D,hD,hp⟩ := hp η hη
  refine of_dominated hK (show 0 < max (C * mark 1 a η) D from
    hD.trans_le (le_max_right ..)) ha he ?_
  filter_upwards [hl,hp,eventually_gt_atTop 0] with R hl hp hR
  exact ⟨vacuum ν T M R K,vacuum_empty _ _ _ _ _,
    dominated hR hK ha.le hB hη ht hC hD.le hl hp⟩

/-- No bound on high cumulants is required. Only genuine low-order
critical cumulants and separated residual predictions occur here. -/
theorem twelve (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hl : ∀ᶠ R in atTop, Low ν T M R 12 (11/4) C)
    (hp : ∀ η > (0 : ℝ), ∃ D > (0 : ℝ), ∀ᶠ R in atTop,
      Split ν T M R 12 B η (11/4) D) :
    Forest ν T M :=
  forest (by decide) (by norm_num) (by norm_num [exponent]) hB hC hl hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant
end
