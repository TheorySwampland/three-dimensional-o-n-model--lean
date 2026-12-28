module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Finite
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.Linarith

/-! Transfer the physical estimate to the limiting finite predictor
before comparing fields on a coupling. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union

open Critical Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Mesh (field)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Finite I] {D : I → Set (Point 2)} {b : I → ℕ → Cut} {c : ℕ → Cut}
    {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {A : ℕ → I → Set Site} {μ : FieldLaw 2} {Y : Field 2 → ℝ}

theorem Error.estimate (hu : Error ν S z a A b Y) (hS : IsRawField S)
    (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hc : Generates (⋃ i, D i) μ c) (hb : ∀ i j, ∃ k, c k = b i j)
    (ha : Contains (⋃ i, D i) a (fun n => ⋃ i, A n i)) (hY : Continuous Y)
    (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      let F := field S z (a n)
      (∫ σ, ((ν.toMeasure[Y ∘ F | ⨆ i, Cell.information (A n i)]) σ -
        Strong.Record.mean μ c k Y (Cell.read c k (F σ)))^2 ∂ν.toMeasure) < ε := by
  have hε : 0 < ε/6 := by positivity
  filter_upwards [hu.uniform hS hc hb ha hY.measurable hy hε] with k hk
  filter_upwards [hk,(Mesh.finite hS h hc hY hy k).eventually_lt_const hε] with n hn hz F
  have hf : Measurable F := (lattice_scaled hS z (a n)).1
  have hX : MemLp (Y ∘ F) 2 ν.toMeasure :=
    MemLp.of_bound (hY.measurable.comp hf).aestronglyMeasurable 1 (.of_forall fun σ =>
      (Real.norm_of_nonneg (hy (F σ)).1).trans_le (hy (F σ)).2)
  have hm := Strong.Coupling.row_memLp ν.toMeasure c k (Cell.mean ν c k F (Y ∘ F)) hf
  have hr := Strong.Coupling.row_memLp ν.toMeasure c k (Strong.Record.mean μ c k Y) hf
  have hp := Strong.Coupling.chain
    (hX.condExp (m := ⨆ i, Cell.information (A n i)) one_le_two) hm hr hr
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, add_zero] at hp
  dsimp only at hn hz
  exact hp.trans_lt (by linarith only [hn,hz])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union
