module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Leaf
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Initial

/-! At each fixed spin sample, group all changes of the actual
private rows into connected components. The same grouping works
for each prescribed letter assignment in the table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Joining.Experiment (Layout Rows Prices)
open Translation.Vacuum (blocks pieces)
open scoped Classical

variable {B U : Type} [Fintype B] [Fintype U] {m N : ℕ} {L : Layout m}
    (r : Rows L B) (p : Prices L B) (J : Word B m → Law U) (b : U → B)
    (G : Gas ↥L.leaf) (q : SpinConfiguration 2 → ↥L.leaf → U → ℝ)

def changed (σ : SpinConfiguration 2) (z : ↥L.leaf → U) :=
  ∑ t ∈ (blocks G).families (pieces G univ),
    Lift.letters id univ (q σ) (Lift.grouped (tiltedRow r p J σ) (q σ)) t z

theorem changed_eq (σ : SpinConfiguration 2) (z : ↥L.leaf → U) :
    changed r p J G q σ z = ∏ i, tiltedRow r p J σ i (z i) :=
  (Lift.initial_letters G univ (tiltedRow r p J σ) (q σ) z).symm

theorem numerator (ν : ProbabilityMeasure (SpinConfiguration 2))
    (h : box N ⊆ L.leaf) (g : Word B N → ℝ) :
    measureLeaf ν r (fun y => priceLeaf p y * initialRead J b h g y) =
      ∫ σ, ∑ z, changed r p J G q σ z * g (b ∘ (z ∘ cut h)) ∂ν.toMeasure := by
  simp_rw [changed_eq]
  exact leaf_integral r p J b ν h g

theorem denominator_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    measureLeaf ν r (priceLeaf p) =
      ∫ σ, ∑ z, changed r p J G q σ z ∂ν.toMeasure := by
  rw [leaf_denominator]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp_rw [← tilted_sum r p J σ,changed_eq]
  exact Fintype.prod_sum (tiltedRow r p J σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
