module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Retention

/-! Passage of the two directions of the continuous entropy test through
aligned updates, os/vector/patch.md, line 56 and os/vector/bridge.md,
lines 85–95. The second direction retains a lower bound on the exponential
integral. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open Filter MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude (alignedUpdate)

variable {N : ℕ+} {β E E' : ℝ} {i j : Fin N} {hij : i ≠ j} {B : Finset Site}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def TestBound (S : Finset Site) (μ ν : ProbabilityMeasure (SpinConfiguration N))
    (E : ℝ) : Prop :=
  ∀ H : SpinConfiguration N → ℝ, Continuous H →
    (∀ σ τ, (∀ x ∈ S, σ x = τ x) → H σ = H τ) →
    (∫ σ, H σ ∂μ.toMeasure) - Real.log (∫ σ, Real.exp (H σ) ∂ν.toMeasure) ≤ E

theorem TestBound.mono (h : TestBound B μ ν E) (hE : E ≤ E') : TestBound B μ ν E' :=
  fun H hc hd => (h H hc hd).trans hE

theorem TestBound.transfer_left (hr : Hidden.Retains hij β μ μ)
    (he : ∀ᶠ D in atTop, TestBound B (alignedUpdate hij β D μ) ν E) :
    TestBound B μ ν E := by
  intro H hc hd
  apply sub_le_iff_le_add.mpr
  refine hr.upper H hc _ ?_
  filter_upwards [he] with D hD
  exact sub_le_iff_le_add.mp (hD H hc hd)

theorem TestBound.transfer_right (hr : Hidden.Retains hij β μ μ)
    (he : ∀ᶠ D in atTop, TestBound B ν (alignedUpdate hij β D μ) E) :
    TestBound B ν μ E := by
  intro H hc hd
  have hp (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      0 < ∫ σ, Real.exp (H σ) ∂ρ.toMeasure :=
    integral_exp_pos (hc.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  rw [sub_le_comm, Real.le_log_iff_exp_le (hp μ)]
  refine hr.lower (fun σ => Real.exp (H σ)) hc.rexp _ ?_
  filter_upwards [he] with D hD
  exact (Real.le_log_iff_exp_le (hp _)).mp (sub_le_comm.mp (hD H hc hd))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
