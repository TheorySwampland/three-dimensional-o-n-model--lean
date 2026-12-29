module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Measurable.Extension

/-! The uniform finite-volume comparison for bounded Borel box tests. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box

open MeasureTheory StatisticalMechanics

local notation "Ω" => SpinConfiguration 2
local notation "free" => Recovery.Block.Compact.Cut.law

theorem measurable_product :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type*} [DecidableEq ι]
      (I : Finset ι) (o : ι → Site) (r : ι → ℕ) {V : Finset Site},
      (∀ i ∈ I, 1 ≤ r i) →
      (I : Set ι).PairwiseDisjoint (fun i => move (o i) (box (4 * r i))) →
      (∀ i ∈ I, move (o i) (box (4 * r i)) ⊆ V) →
      ∀ f : ι → Ω → ℝ,
        (∀ i ∈ I, Measurable (f i)) →
        (∀ i ∈ I, ∀ σ, 0 ≤ f i σ) →
        (∀ i ∈ I, ∃ M : ℝ, ∀ σ, f i σ ≤ M) →
        (∀ i ∈ I, DependsOn (f i) (move (o i) (box (r i)) : Set Site)) →
        (∫ σ, ∏ i ∈ I, f i σ ∂(free V).toMeasure) ≤
          C ^ I.card * ∏ i ∈ I, ∫ σ, f i σ ∂(free (move (o i) (box (4 * r i)))).toMeasure := by
  obtain ⟨C, hC, h⟩ := continuous_product
  refine ⟨C, hC, fun {ι} _ I o r {V} hr hdis hV => ?_⟩
  exact bounded_product_tests I (fun i => move (o i) (box (r i))) (free V)
    (fun i => free (move (o i) (box (4 * r i)))) (pow_nonneg (zero_le_one.trans hC) _)
    (h I o r hr hdis hV)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box
