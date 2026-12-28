module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Fixed

/-! # Variation cost on a refreshed physical grid

It suffices to control the dose integrals on one side. The bound is
uniform in the remaining data and the refresh preserves either Palm
law. The constants account for the enlarged table and its lever arms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open Height.Distance
open NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (p : Part)

/-- Pointwise information input at fixed geometry, priorities and
opposite height field. -/
def HeightBudget (a : Bool) (ω : Sample) (k : Label) (d : ℝ) : Prop :=
  ∀ j b, Budget N.k N.D
    (loss ν r (N.insertEquiv ω k) (N.family W ν r ω k a (insert k (N.patch ω k)))
      (N.family W ν r ω k a (N.patch ω k)) j (0,b)) d

theorem integrable_affineChange_height (a : Bool) (ω : Sample) (k : Label) :
    Integrable (fun η => N.affineChange W ν r p (replaceHeight a ω η) k)
      Height.law.toMeasure := by
  simp_rw [N.affineChange_replaceHeight]
  apply integrable_cost
  exact fun j b => distance_integrable ν r _ _ _ N.k N.D j (0,b)

theorem affineChange_height (hc : N.Comparable) (a : Bool) (ω : Sample) (k : Label)
    {d : ℝ} (hd : 0 ≤ d) (h : N.HeightBudget W ν r a ω k d) :
    (∫ η, N.affineChange W ν r p (replaceHeight a ω η) k ∂Height.law.toMeasure) ≤
      9 * (capacity N.k * 5 ^ 3) * 500 * N.depth k.1 ^ 4 * d := by
  simp_rw [N.affineChange_replaceHeight]
  have hs : N.patch ω k ⊆ insert k (N.patch ω k) := Finset.subset_insert _ _
  have h₀ := zero_le_one.trans (N.depth_one k.1)
  have hp : ∀ j, ‖(N.patchTable W ν r ω k).pos j‖ ≤ 500 * N.depth k.1 :=
    N.survey_pos W ν r hs (N.patchTable W ν r ω k).root
  have hu := weighted ν r (N.insertEquiv ω k)
    (N.family W ν r ω k a (insert k (N.patch ω k)))
    (N.family W ν r ω k a (N.patch ω k)) p hp (N.family_signal W ν r ω k a) hd h
  refine hu.trans (le_trans (b := 9 * (capacity N.k * 5 ^ 3 * N.depth k.1 ^ 3) *
    (500 * N.depth k.1) * d) ?_ (le_of_eq ?_))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((Grid.card_le_dimension _).trans (N.patch_dimension hc hs)) (by norm_num : (0:ℝ) ≤ 9))
        (by positivity : 0 ≤ 500 * N.depth k.1)) hd
  · ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
