module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Measurable
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Limit

/-! The same box comparison holds in any critical free boundary state.
Continuous tests pass to the weak limit before the Borel extension. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box

open MeasureTheory Filter StatisticalMechanics NonGaussian
open scoped Topology

local notation "Ω" => SpinConfiguration 2
local notation "free" => Recovery.Block.Compact.Cut.law

theorem continuous_law :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ν : ProbabilityMeasure Ω}, IsFreeBoundaryState betaChi ν →
      ∀ {ι : Type*} [DecidableEq ι] (I : Finset ι) (o : ι → Site) (r : ι → ℕ),
      (∀ i ∈ I, 1 ≤ r i) →
      (I : Set ι).PairwiseDisjoint (fun i => move (o i) (box (4 * r i))) →
      ∀ f : ι → Ω → ℝ,
        (∀ i ∈ I, Continuous (f i)) →
        (∀ i ∈ I, ∀ σ, 0 ≤ f i σ) →
        (∀ i ∈ I, DependsOn (f i) (move (o i) (box (r i)) : Set Site)) →
        (∫ σ, ∏ i ∈ I, f i σ ∂ν.toMeasure) ≤
          C ^ I.card * ∏ i ∈ I, ∫ σ, f i σ ∂(free (move (o i) (box (4 * r i)))).toMeasure := by
  obtain ⟨C, hC, h⟩ := continuous_product
  refine ⟨C, hC, fun {ν} hν {ι} _ I o r hr hdis f hc hp hd => ?_⟩
  have ht : Tendsto (fun j => free (box j)) atTop (𝓝 ν) :=
    (isFreeBoundaryState_iff_tendsto _ _ (fun _ => Stress.Fixed.exterior 0)).mp hν
  let G : C(Ω, ℝ) := ⟨fun σ => ∏ i ∈ I, f i σ, continuous_finsetProd _ hc⟩
  refine le_of_tendsto (((ProbabilityMeasure.continuous_integral_continuousMap G).tendsto ν).comp ht) ?_
  filter_upwards [(eventually_all_finset I).mpr
    (fun i _ => eventually_subset_box (move (o i) (box (4 * r i))))] with j hj
  exact h I o r hr hdis hj f hc hp hd

theorem measurable_law :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ν : ProbabilityMeasure Ω}, IsFreeBoundaryState betaChi ν →
      ∀ {ι : Type*} [DecidableEq ι] (I : Finset ι) (o : ι → Site) (r : ι → ℕ),
      (∀ i ∈ I, 1 ≤ r i) →
      (I : Set ι).PairwiseDisjoint (fun i => move (o i) (box (4 * r i))) →
      ∀ f : ι → Ω → ℝ,
        (∀ i ∈ I, Measurable (f i)) →
        (∀ i ∈ I, ∀ σ, 0 ≤ f i σ) →
        (∀ i ∈ I, ∃ M : ℝ, ∀ σ, f i σ ≤ M) →
        (∀ i ∈ I, DependsOn (f i) (move (o i) (box (r i)) : Set Site)) →
        (∫ σ, ∏ i ∈ I, f i σ ∂ν.toMeasure) ≤
          C ^ I.card * ∏ i ∈ I, ∫ σ, f i σ ∂(free (move (o i) (box (4 * r i)))).toMeasure := by
  obtain ⟨C, hC, h⟩ := continuous_law
  refine ⟨C, hC, fun {ν} hν {ι} _ I o r hr hdis => ?_⟩
  exact bounded_product_tests I (fun i => move (o i) (box (r i))) ν
    (fun i => free (move (o i) (box (4 * r i)))) (pow_nonneg (zero_le_one.trans hC) _)
    (h hν I o r hr hdis)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box
