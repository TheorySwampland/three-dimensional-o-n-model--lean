module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Interleave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Minimum
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.Linarith

/-! Interleave the separate magnetic records and replace the finite
mesh mean by the limiting finite predictor before using a coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union

open Planar.Recovery
open Recovery.Block (Generates Contains Inside)
open Critical Filter MeasureTheory
local notation "Ω" => SpinConfiguration 2

def Error {I : Type} (ν : ℕ → ProbabilityMeasure Ω) (S : LatticeFamily) (z : ℕ → Spacing)
    (a : ℕ → Spacing) (A : ℕ → I → Set Site) (b : I → ℕ → Cut) (Y : Field 2 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    let F := Strong.Mesh.field S (fun _ => z n) (a n)
    (∫ σ, (((ν n).toMeasure[Y ∘ F | ⨆ i, Cell.information (A n i)]) σ -
      ((ν n).toMeasure[Y ∘ F |
        MeasurableSpace.comap (fun σ i => Cell.read (b i) j (F σ)) inferInstance]) σ)^2
        ∂(ν n).toMeasure) < ε

open QFTInfra.Foundation
open Strong.Mesh (field)
open Recovery.Block.Union (cofinal minimum information_le information)
open scoped Topology

variable {I : Type} [Finite I] {D : I → Set (Point 2)} {b : I → ℕ → Cut} {c : ℕ → Cut}
    {ν : ℕ → ProbabilityMeasure Ω} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {A : ℕ → I → Set Site} {μ : FieldLaw 2} {Y : Field 2 → ℝ}

theorem Error.uniform (hu : Error ν S z a A b Y) (hS : IsRawField S)
    (hc : Generates (⋃ i, D i) μ c) (hb : ∀ i j, ∃ k, c k = b i j)
    (ha : Contains (⋃ i, D i) a (fun n => ⋃ i, A n i)) (hY : Measurable Y)
    (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      let F := field S (fun _ => z n) (a n)
      (∫ σ, (((ν n).toMeasure[Y ∘ F | ⨆ i, Cell.information (A n i)]) σ -
        Cell.mean (ν n) c k F (Y ∘ F) (Cell.read c k (F σ)))^2 ∂(ν n).toMeasure) < ε := by
  obtain ⟨j,hj⟩ := (hu ε he).exists
  filter_upwards [cofinal hb j] with k hk
  filter_upwards [hj,Opening.Block.Prediction.available hS z hc ha k] with n hn hn' F
  have hf : Measurable F := (lattice_scaled hS (fun _ => z n) (a n)).1
  have hr : Measurable[⨆ i, Cell.information (A n i)] (fun σ => Cell.read c k (F σ)) := by
    rw [information]
    exact Cell.measurable_local ((Cell.measurable_read c k).comp hf) (Cell.depends_read c k hn')
  exact lt_of_le_of_lt (minimum (ν n) c k (information_le (A n)) hf hr (hY.comp hf)
    (fun σ => hy (F σ)) (stronglyMeasurable_condExp.measurable.mono (hk F) le_rfl)) hn

theorem Error.estimate (hu : Error ν S z a A b Y) (hS : IsRawField S)
    (h : Tendsto (fun n => law (ν n) S (fun _ => z n) (a n)) atTop (𝓝 μ))
    (hc : Generates (⋃ i, D i) μ c) (hb : ∀ i j, ∃ k, c k = b i j)
    (ha : Contains (⋃ i, D i) a (fun n => ⋃ i, A n i)) (hY : Continuous Y)
    (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      let F := field S (fun _ => z n) (a n)
      (∫ σ, (((ν n).toMeasure[Y ∘ F | ⨆ i, Cell.information (A n i)]) σ -
        Strong.Record.mean μ c k Y (Cell.read c k (F σ)))^2 ∂(ν n).toMeasure) < ε := by
  have hε : 0 < ε/6 := by positivity
  filter_upwards [hu.uniform hS hc hb ha hY.measurable hy hε] with k hk
  filter_upwards [hk,(Opening.Block.Mesh.finite hS h hc hY hy k).eventually_lt_const hε] with n hn hz F
  have hf : Measurable F := (lattice_scaled hS (fun _ => z n) (a n)).1
  have hX : MemLp (Y ∘ F) 2 (ν n).toMeasure :=
    MemLp.of_bound (hY.measurable.comp hf).aestronglyMeasurable 1 (.of_forall fun σ =>
      (Real.norm_of_nonneg (hy (F σ)).1).trans_le (hy (F σ)).2)
  have hm := Strong.Coupling.row_memLp (ν n).toMeasure c k (Cell.mean (ν n) c k F (Y ∘ F)) hf
  have hr := Strong.Coupling.row_memLp (ν n).toMeasure c k (Strong.Record.mean μ c k Y) hf
  have hp := Strong.Coupling.chain
    (hX.condExp (m := ⨆ i, Cell.information (A n i)) one_le_two) hm hr hr
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, add_zero] at hp
  dsimp only at hn hz
  exact hp.trans_lt (by linarith only [hn,hz])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union
end
