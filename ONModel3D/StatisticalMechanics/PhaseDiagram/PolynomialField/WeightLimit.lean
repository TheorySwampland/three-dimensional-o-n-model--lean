module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Partition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Fixed-torus comparison and limit in embedding/polynomial.md, lines 83–88.
The labels are fixed, so the product of the finitely many edge bounds
dominates every sufficiently late weight. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open Filter MeasureTheory Periodic StatMech.FrontierA
open scoped Topology

variable {N : ℕ+} {k : ℕ} (g : DyadicTorus k → ℝ)

section Comparison

variable {K L : ℝ → Spin N → Spin N → ℝ}

theorem weight_mono (h0 : ∀ u x y, 0 ≤ K u x y) (hle : ∀ u x y, K u x y ≤ L u x y)
    (η : Config N k) : weight K g η ≤ weight L g η := by
  unfold weight
  exact Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => h0 _ _ _)
    fun _ _ => Finset.prod_le_prod₀ (fun _ _ => h0 _ _ _) fun _ _ => hle _ _ _

theorem partition_mono (hK : ∀ u, Continuous (Function.uncurry (K u)))
    (hL : ∀ u, Continuous (Function.uncurry (L u)))
    (h0 : ∀ u x y, 0 ≤ K u x y) (hle : ∀ u x y, K u x y ≤ L u x y) :
    partition K g ≤ partition L g :=
  integral_mono ((continuous_weight K hK g).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_weight L hL g).integrable_of_hasCompactSupport (.of_compactSpace _))
    (weight_mono g h0 hle)

end Comparison

variable {K : ℕ → ℝ → Spin N → Spin N → ℝ} {L : ℝ → Spin N → Spin N → ℝ}

theorem tendsto_weight (ht : ∀ u x y, Tendsto (fun n => K n u x y) atTop (𝓝 (L u x y)))
    (η : Config N k) :
    Tendsto (fun n => weight (K n) g η) atTop (𝓝 (weight L g η)) := by
  unfold weight
  exact tendsto_finsetProd _ fun _ _ => tendsto_finsetProd _ fun _ _ => ht _ _ _

theorem tendsto_partition
    (hc : ∀ᶠ n in atTop, ∀ u, Continuous (Function.uncurry (K n u)))
    (ht : ∀ u x y, Tendsto (fun n => K n u x y) atTop (𝓝 (L u x y)))
    (A : ℝ → ℝ) (ha : ∀ᶠ n in atTop, ∀ u x y, |K n u x y| ≤ A u) :
    Tendsto (fun n => partition (K n) g) atTop (𝓝 (partition L g)) := by
  let B := ∏ x, ∏ j : Fin 3, A (g x - g (x + isingTorusStep j))
  refine tendsto_integral_filter_of_dominated_convergence (F := fun n => weight (K n) g)
    (f := weight L g) (μ := spinProduct N (DyadicTorus k)) (fun _ => B)
    ?_ ?_ (integrable_const _) (ae_of_all _ (tendsto_weight g ht))
  · filter_upwards [hc] with n hn using (continuous_weight (K n) hn g).aestronglyMeasurable
  · filter_upwards [ha] with n hn
    refine ae_of_all _ fun η => ?_
    simp only [Real.norm_eq_abs, weight, Finset.abs_prod]
    exact weight_mono (K := fun u x y => |K n u x y|) (L := fun u _ _ => A u)
      g (fun _ _ _ => abs_nonneg _) hn η

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
end
