module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Definition

/-! The joint observation contains exactly the spins in the union.
For regions sampled on a fixed continuum set, compact support gives
availability at every mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union

open Critical Filter MeasureTheory Scaling QFTInfra.Foundation
local notation "Ω" => SpinConfiguration 2

variable {I : Type}

theorem information (A : I → Set Site) :
    (⨆ i, Cell.information (A i)) = Cell.information (⋃ i, A i) := by
  refine le_antisymm (iSup_le fun i => ?_) ?_
  · rw [Cell.information_eq,Cell.information_eq]
    exact StatisticalMechanics.CenterPlane.observed_mono (Set.subset_iUnion A i)
  let T := ⋃ i, A i
  have hm : Measurable[⨆ i, Cell.information (A i)]
      (T.domRestrict (π := fun _ => Spin 2)) := by
    refine @Measurable.of_eval Ω (↥T) (fun _ => Spin 2)
      (⨆ i, Cell.information (A i)) _ _ fun x => ?_
    obtain ⟨i,hx⟩ := Set.mem_iUnion.mp x.property
    have h : Measurable[Cell.information (A i)] (fun σ : Ω => σ x.val) :=
      Cell.measurable_local (measurable_pi_apply _) (fun _ _ he => he x.val hx)
    exact h.mono (le_iSup (fun k => Cell.information (A k)) i) le_rfl
  exact hm.comap_le

theorem information_le (A : I → Set Site) :
    (⨆ i, Cell.information (A i)) ≤ inferInstanceAs (MeasurableSpace Ω) :=
  iSup_le fun i => Cell.information_le (A i)

theorem contains (D : I → Set (Point 2)) (a : ℕ → Spacing) :
    Contains (⋃ i, D i) a (fun n => ⋃ i, location (a n) ⁻¹' D i) := by
  intro f hf
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [← Set.preimage_iUnion]
  exact Set.preimage_mono hf.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union
