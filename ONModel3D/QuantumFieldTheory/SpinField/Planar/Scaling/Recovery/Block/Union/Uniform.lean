module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Interleave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Minimum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Prediction

/-! Each prescribed simultaneous report becomes available in a long
enough combined record. Each such prefix in turn uses only observed
spins once the mesh is fine enough. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union

open Critical Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Mesh (field)
local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Finite I] {D : I → Set (Point 2)} {b : I → ℕ → Cut} {c : ℕ → Cut}
    {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {A : ℕ → I → Set Site} {μ : FieldLaw 2} {Y : Field 2 → ℝ}

theorem Error.uniform (hu : Error ν S z a A b Y) (hS : IsRawField S)
    (hc : Generates (⋃ i, D i) μ c) (hb : ∀ i j, ∃ k, c k = b i j)
    (ha : Contains (⋃ i, D i) a (fun n => ⋃ i, A n i)) (hY : Measurable Y)
    (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      let F := field S z (a n)
      (∫ σ, ((ν.toMeasure[Y ∘ F | ⨆ i, Cell.information (A n i)]) σ -
        Cell.mean ν c k F (Y ∘ F) (Cell.read c k (F σ)))^2 ∂ν.toMeasure) < ε := by
  obtain ⟨j,hj⟩ := (hu ε he).exists
  filter_upwards [cofinal hb j] with k hk
  filter_upwards [hj,Prediction.available hS z hc ha k] with n hn hn' F
  have hf : Measurable F := (lattice_scaled hS z (a n)).1
  have hr : Measurable[⨆ i, Cell.information (A n i)] (fun σ => Cell.read c k (F σ)) := by
    rw [information]
    exact Cell.measurable_local ((Cell.measurable_read c k).comp hf) (Cell.depends_read c k hn')
  exact lt_of_le_of_lt (minimum ν c k (information_le (A n)) hf hr (hY.comp hf)
    (fun σ => hy (F σ)) (stronglyMeasurable_condExp.measurable.mono (hk F) le_rfl)) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union
