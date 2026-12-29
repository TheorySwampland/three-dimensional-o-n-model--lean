module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Arm.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Restriction

/-! Comparing the two tests on a single coupled table removes the displaced bonds without any change of temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Arm

open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Gap.Arm (BondState)
open Stress.Fixed.Gap.Arm.Band (subtable)
open Equator.Window.Ramp.Budget.Trial.Affinity.Arm (Bad Double)
open Length (in_band)
open Classical

open Exclusion.Delete.Bond (restrict)

variable {A B U W : Finset Site} {L s : ℕ}

theorem loss_event (β : Length.Band) (Λ A U B : Finset Site) :
    loss β Λ A U B = (Exclusion.Delete.Bond.law (fun _ => (β:ℝ)) (XY.freeLaw β Λ)).toMeasure.real
      (restrict A ⁻¹' {ω | Bad U B ω}) := by
  rw [loss,← Infrared.Arm.event (in_band β.property).1.le]
  simp only [Finset.coe_filter,Finset.mem_univ,true_and]

theorem loss_le_one (β : Length.Band) (Λ A U B : Finset Site) :
    loss β Λ A U B ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (Bad U B) _)
    (fun ω _ _ => Rewire.probability_nonneg (in_band β.property).1.le _ ω)).trans_eq
    (Infrared.Arm.total (in_band β.property).1.le _ _)

theorem loss_swap (β : Length.Band) (Λ A U B : Finset Site) :
    loss β Λ A U B = loss β Λ A B U := by
  have h : Bad (A := A) U B = Bad B U := funext fun _ => propext
    ⟨fun h i => (h i).symm, fun h i => (h i).symm⟩
  unfold loss
  rw [h]

theorem loss_restrict (β : Length.Band) (Λ : Finset Site) (hW : W ⊆ A)
    (hs : 1 ≤ s) (hL : s < L) (hw : box L \ box (s - 1) ⊆ W)
    (hu : U ⊆ box (s - 1)) (hb : ∀ y ∈ B, y ∉ box (L - 1)) :
    loss β Λ A U B ≤ loss β Λ W (cubeWall s) (cubeWall L) := by
  rw [loss_event,loss_event]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  have h : Bad U B (restrict A ω) := hω
  exact fun i => (h i).restrict hW hs hL hw hu hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Arm
end
