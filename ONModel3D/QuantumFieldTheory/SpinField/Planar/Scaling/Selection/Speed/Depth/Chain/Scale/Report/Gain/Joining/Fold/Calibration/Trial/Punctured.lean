module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Direction

/-! Recover the center of a stationary chart from a nonzero sample on its constant direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Filter
open scoped Topology

variable {X κ ι : Type} [Fintype ι] {φ : X → κ → ℝ}
    {π : (ι → ℝ) → X} {P : X → Prop}

theorem Direction.of_punctured
    (h : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ v : Direction φ π, P (π (t • v.val))) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ v : Direction φ π, P (π (t • v.val)) := by
  filter_upwards [eventually_nhdsWithin_iff.mp h] with t ht v
  by_cases he : t = 0
  · subst t
    have h₀ : φ (π 0) = 0 := by simpa only [zero_smul] using v.property.2.self_of_nhds
    let z : Direction φ π := ⟨0,by simp,Eventually.of_forall fun t => by simpa using h₀⟩
    obtain ⟨s,hs⟩ := h.exists
    simpa only [z,smul_zero,zero_smul] using hs z
  exact ht he v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
