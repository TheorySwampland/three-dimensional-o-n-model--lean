module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Prediction.Window

/-! # Noisy regional samples from a common initial record -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Prediction

open Critical Filter MeasureTheory Cell Scaling Stress.Fixed QFTInfra.Foundation
open Recovery.Prediction (row measurable_row compare)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {D U : Set (Point 2)} {C d : ℝ} {noise : ProbabilityMeasure ℝ}
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {b : ℕ → Cut} {ι : Type*} {l : Filter ι} {a : ι → Spacing}

theorem finite (hS : IsRawField S) (ha : Tendsto a l atBot)
    (h : Tendsto (fun i => law ν S z (a i)) l (𝓝 μ)) (hb : Generates D μ b)
    (hs : Block.Smooth.Net D ν S z) (hU : IsCompact U) (hu : U ⊆ D) (hn : noise.toMeasure ≪ volume)
    (m : ℕ) (hC : 0 < C) (hd : 0 < d) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i in l,
      ∀ W : Sample U (a i) (z (a i)) C m, ∀ q : (Fin m → ℝ) → ℝ, Gap.Report.Test q 1 →
        ∃ u : Row j → ℝ,
          (∫ σ, |W.value noise q σ - u (row b j S z (a i) σ)| ∂ν.toMeasure) ≤ d := by
  obtain ⟨e,he,hc⟩ := compare hn m hd
  filter_upwards [window hS ha h hb hs hU hu hC he] with j hj
  filter_upwards [hj] with i hi W q hq
  choose g hg using fun k => hi W.sites W.inside (W.weight k) (W.bound k) (W.color k)
  let G (r : Row j) (k : Fin m) := g k r
  have hm : Measurable (G ∘ row b j S z (a i)) :=
    (measurable_of_finite G).comp (measurable_row hS b j z _)
  exact ⟨Gap.Report.smooth noise q ∘ G,hc ν.toMeasure W.continuous.measurable hm hg _ hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Prediction
end
