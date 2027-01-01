module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Interior

/-! The test passed to the first block is again a bounded test,
uniformly in all later transition rules. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

variable [Fintype B] [Nonempty B] (K : Rules B m)

theorem relay_bound {f : (↥L.nodes → B) → ℝ} (hf : ∀ z, f z ∈ Set.Icc (0:ℝ) 1)
    (x : ↥L.leaf → B) : relay K f x ∈ Set.Icc (0:ℝ) 1 := by
  have hp (z : ↥L.nodes → B) : 0 ≤ ∏ i, laterWeight K z i := by
    refine prod_nonneg ?_
    rintro ⟨⟨_|j,v⟩,hv⟩ _
    · exact zero_le_one
    exact (Law.positive ..).le
  constructor
  · refine sum_nonneg fun z _ => ite_nonneg (mul_nonneg (hp z) (hf z).1) le_rfl
  rw [← relay_one (K 0 0 Classical.ofNonempty) K x]
  refine sum_le_sum fun z _ => ?_
  split
  · exact mul_le_mul_of_nonneg_left (hf z).2 (hp z)
  exact le_rfl

theorem central_bound {s : ℕ} (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    {g : (↥A → B) → ℝ} (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (y : ↥(box s) → B) : central K ha g y ∈ Set.Icc (0:ℝ) 1 :=
  relay_bound K (f := g ∘ stops A ha) (fun _ => hg _) _

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
