module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Prediction.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Prediction.Noise

/-! Binning a finite collection of noisy magnetic windows. The row
predictor can depend on the windows and the test, while its accuracy,
prefix threshold and mesh threshold are uniform over all choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Prediction

open Critical Filter MeasureTheory Cell Scaling Stress.Fixed Stress.Fixed.Construction
open scoped Topology
local notation "Ω" => SpinConfiguration 2

structure Sample (a t : Spacing) (C : ℝ) (m : ℕ) where
  sites : Finset Site
  inside : (sites : Set Site) ⊆ location a ⁻¹' cube
  weight : Fin m → Site → ℝ
  color : Fin m → Fin 2
  bound : ∀ i x, x ∈ sites → |weight i x| ≤ C * a.val ^ 3 * t.val

variable {a₀ t : Spacing} {m : ℕ} {C d : ℝ} {noise : ProbabilityMeasure ℝ}

def Sample.signal (W : Sample a₀ t C m) (σ : Ω) := fun i =>
  Signal.field W.sites (W.weight i) (W.color i) σ

def Sample.value (W : Sample a₀ t C m) (noise : ProbabilityMeasure ℝ)
    (q : (Fin m → ℝ) → ℝ) := Gap.Report.smooth noise q ∘ W.signal

theorem Sample.continuous (W : Sample a₀ t C m) : Continuous W.signal :=
  continuous_pi fun _ => Signal.continuous_field ..

theorem Sample.test (W : Sample a₀ t C m) {q : (Fin m → ℝ) → ℝ}
    (hq : Gap.Report.Test q 1) : Gap.Report.Test (W.value noise q) 1 :=
  (Gap.Report.smooth_test noise hq).comp W.continuous.measurable

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {b : ℕ → Cut} {ι : Type*} {l : Filter ι} {a : ι → Spacing}

theorem finite (hS : IsRawField S) (ha : Tendsto a l atBot)
    (h : Tendsto (fun i => law ν S z (a i)) l (𝓝 μ)) (hb : Generates μ b)
    (hs : Smooth.Net ν S z) (hn : noise.toMeasure ≪ volume)
    (m : ℕ) (hC : 0 < C) (hd : 0 < d) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i in l,
      ∀ W : Sample (a i) (z (a i)) C m, ∀ q : (Fin m → ℝ) → ℝ, Gap.Report.Test q 1 →
        ∃ u : Row j → ℝ,
          (∫ σ, |W.value noise q σ - u (row b j S z (a i) σ)| ∂ν.toMeasure) ≤ d := by
  obtain ⟨e,he,hc⟩ := compare hn m hd
  filter_upwards [window hS ha h hb hs hC he] with j hj
  filter_upwards [hj] with i hi W q hq
  choose g hg using fun k => hi W.sites W.inside (W.weight k) (W.bound k) (W.color k)
  let G (r : Row j) (k : Fin m) := g k r
  have hm : Measurable (G ∘ row b j S z (a i)) :=
    (measurable_of_finite G).comp (measurable_row hS b j z _)
  exact ⟨Gap.Report.smooth noise q ∘ G,hc ν.toMeasure W.continuous.measurable hm hg _ hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Prediction
end
