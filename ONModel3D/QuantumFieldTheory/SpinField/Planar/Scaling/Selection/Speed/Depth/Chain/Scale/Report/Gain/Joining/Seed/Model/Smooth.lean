module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Model.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Power

/-! Use a single list of spin moments throughout the depth selections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open MeasureTheory StatisticalMechanics NonGaussian Filter Carrier Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine)
open Joining.Experiment (Family)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory

namespace Model

theorem smooth {ν : ProbabilityMeasure Ω} {m L : ℕ} (hν : IsFreeBoundaryState betaChi ν)
    (hs : Steady ν m L) (hL : 1 ≤ L) :
    ∃ B : ℕ → ℝ, (∀ k, 0 ≤ B k) ∧
      ∀ {ι A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {l : Filter ι} {κ : ℝ} {f : Family ι A ν m} (y : Model f κ),
        (∀ᶠ i in l, ∃ j, y.L i = Chain.radius m L j) → y.Smooth l B := by
  have hp (j : ℕ) : 1 ≤ Chain.radius m L j := by
    induction j with
    | zero => exact hL
    | succ j ih =>
      rw [Chain.radius,combine]
      exact ih.trans (Nat.le_add_left _ _)
  obtain ⟨B,hB,hb⟩ := Tier.steady_tame hν hs
  refine ⟨B,hB,?_⟩
  intro ι A _ _ _ _ l κ f y hy
  filter_upwards [hy] with i hi
  obtain ⟨j,hj⟩ := hi
  rw [hj]
  exact ⟨hp j,hb j⟩

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
