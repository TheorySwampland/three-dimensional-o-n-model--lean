module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Slide

/-! Read the new column away from its tip before moving the test to the opposite side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

open Arm.Slot (charge)

variable {S : Finset Sweep.Site → ℝ} {P A E H H' O : Set ℂ}

theorem through (hs : Submodular S) (he : ExteriorMonotone S)
    (hew : Sweep.Window E) (hw : Sweep.Window H) (hw' : Sweep.Window H')
    (ho : Sweep.Window O) (hp : Sweep.Window P) (ha : MeasurableSet A)
    (hm : H ⊆ H') (hxy : Disjoint E (H' \ H)) (hpe : Disjoint P E)
    (hr : ∀ z ∈ P, z ∈ A ↔ z ∈ H') :
    gain S E H - gain S E H' ≤ debit S E H ((H' \ H) \ O) +
      fee S P ((H' \ H) ∩ O) A := by
  let Y := H' \ H
  let Z := Y ∩ O
  let U := Y \ O
  have hu : Sweep.Window U := (hw'.sdiff hw).sdiff ho
  have hz : Sweep.Window Z := (hw'.sdiff hw).inter ho
  have htip : charge S Z ((H \ E) ∪ U) E ≤ fee S P Z A := by
    refine local_charge hs he hp hz ha ((hw.sdiff hew).union hu) hew ?_
      (hxy.symm.mono_left inter_subset_left) hpe ?_
    · exact disjoint_left.mpr fun _ h₁ h₂ =>
        h₁.elim (fun hv => h₂.1.2 hv.1) (fun hv => hv.2 h₂.2)
    intro z h' hn
    rw [hr z h']
    have : z ∉ E := disjoint_left.mp hpe h'
    dsimp only [U,Z,Y] at hn ⊢
    grind
  have hend : H' = H ∪ (U ∪ Z) := by
    dsimp only [U,Z,Y]
    grind
  have hsub : U ∪ Z ⊆ Y := union_subset sdiff_subset inter_subset_left
  calc
    _ = gain S E H - gain S E (H ∪ (U ∪ Z)) := by rw [← hend]
    _ = debit S E H U + charge S Z ((H \ E) ∪ U) E := by
      rw [gain_sub S hew hw (hu.union hz) (hxy.mono_right hsub),debit,
        Arm.Slot.chain S hew (hw.sdiff hew) hu hz,Arm.Slot.charge_symm S E _ Z]
      rfl
    _ ≤ _ := add_le_add le_rfl htip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
