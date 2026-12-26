module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.First.Prediction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Matrix.Input

/-! Predicting a single exceptional coordinate without projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Finset Filter Terminal

variable {N : ℕ+} {β A ε b η B c : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {R r k : ℕ} {p : ℤ} {M : Mesh A R r p ε}

/-- The same full-box input used in the arbitrary-band bound also covers the
one exceptional slot, for which no frequency gain is needed. -/
theorem Control.far (hc : Control i j ν M k b c B) (h : Setting β ν i j) :
    Predicted ν p (zone A R r p True) (signalAt i j ν R) 1 ((r:ℝ)^B) := by
  have hr := M.scales.r_pos
  have hh := (hc 1 le_rfl (by omega) ∅ (fun _ => 1) (fun _ => diagonal)
    (fun _ he => False.elim (notMem_empty _ he)) (fun _ _ => ⟨rfl, rfl⟩)).2
  simp only [prod_empty, mul_one, pow_one] at hh
  exact Predicted.of_rows le_rfl (M.far_cover.trans M.far_range) (signal_bound i j ν R)
    (fun _ _ => read_identity h (origin p) _) hh

theorem far_prediction (h : Setting β ν i j) (hf : FineCoarse i j ν) (hz : FineZero i j ν) :
    ∃ η₁ > (0:ℝ), ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ, ∀ A ≥ (10:ℝ),
      ∃ B ≥ (0:ℝ), Along i j ν η C₀ fun R r => ∀ {p : ℤ} {ε : ℝ} (_ : Mesh A R r p ε),
        Predicted ν p (zone A R r p True) (signalAt i j ν R) 1 ((r:ℝ)^B) := by
  obtain ⟨_, _, k₀, η₁, hη₁, hc⟩ := control hf hz
  refine ⟨η₁, hη₁, fun η hη hη' C₀ A hA => ?_⟩
  obtain ⟨B, hB, hh⟩ := hc η hη hη' C₀ 1 k₀ le_rfl A hA
  exact ⟨B, hB, hh.mono fun _ _ h₁ {_ _} M => (h₁ M).far h⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
