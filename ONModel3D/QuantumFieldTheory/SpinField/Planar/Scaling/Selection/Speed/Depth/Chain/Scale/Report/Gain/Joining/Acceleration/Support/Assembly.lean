module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Price

/-! A support may meet more than one parent. The price
increment is estimated before the diagrams are merged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Slot (price price_pos Mass Local ValidLocal)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y : Finset Site} {n : ℕ}

open Critical (Spacing)
open Network.Flow.Slot (shrinkBy size)
open Letter.Period.Magnetic.Placement (place shift translate)
open Network.Volume (unitVolume)

open Letter.Period.Magnetic.Placement (empty stack free_stack price_stack measurable_stack
  legal_place tuned_place center_shift last_shift measurable_place)
variable {Z : Finset Site} {P : Fin n → Finset Site}

theorem joined {w z : Flow.Family} (hw : Carrier F u r X w) (hz : Carrier F u r X z)
    (h : FreePair F.protect F.ratio.val w z) : Carrier F u r X (join w z) := by
  refine ⟨Legal.join hw.1 hz.1 h,Slot.tuned_join F hw.2.1 hz.2.1,fun i => ?_⟩
  cases i using Fin.addCases with
  | left i => simpa only [Flow.join,Fin.append_left] using hw.2.2 i
  | right i => simpa only [Flow.join,Fin.append_right] using hz.2.2 i

theorem stacked {w : Fin n → Flow.Family} (hw : ∀ i, Carrier F u r X (w i))
    (h : Pairwise fun i j => FreePair F.protect F.ratio.val (w i) (w j)) :
    Carrier F u r X (stack w) := by
  induction n with
  | zero => exact (unit F u r X).property
  | succ n ih =>
    rw [stack]
    refine joined (hw 0) (ih (w := fun i => w i.succ) (fun i => hw i.succ)
      (fun {_ _} hij => h ((Fin.succ_injective _).ne hij))) ?_
    exact (free_stack (w := fun i : Fin n => w i.succ) (fun i => h i.succ_ne_zero)).swap

namespace Layout

variable (L : Layout F u v r s P Y) (w : ∀ i, Fiber F u r (P i))

def assemble : Fiber F v s Y := ⟨_,stacked (L.supported w) (L.separate w)⟩

theorem measurable_assemble : Measurable L.assemble := by
  have hm : Measurable L.family := measurable_pi_iff.mpr fun i =>
    (measurable_place (L.center i) (L.scale i)).comp
      (measurable_subtypeVal.comp (measurable_pi_apply i))
  exact ((measurable_stack _).comp hm).subtype_mk

def ratio (η : ℝ) := Slot.price F η (L.assemble w).val / ∏ i, Slot.price F η (w i).val

def cost (η : ℝ) :=
  Real.exp η * ∏ i, ((L.scale i).val^(-Letter.Period.Magnetic.Placement.loss F η))^(P i).card

theorem cost_pos (η : ℝ) : 0 < L.cost η :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ => pow_pos
    (Real.rpow_pos_of_pos (L.scale i).property _) _)

theorem measurable_ratio (η : ℝ) : Measurable (fun w => L.ratio w η) :=
  ((Slot.measurable_price F η).comp
    (measurable_subtypeVal.comp L.measurable_assemble)).div
      (Finset.measurable_prod _ fun i _ => (Slot.measurable_price F η).comp
        (measurable_subtypeVal.comp (measurable_pi_apply i)))

theorem ratio_pos (η : ℝ) : 0 < L.ratio w η :=
  div_pos (Slot.price_pos _ _ _) (Finset.prod_pos fun _ _ => Slot.price_pos _ _ _)

theorem ratio_le (hA : 1 ≤ F.protect) (hu : u < 1/2) {η : ℝ} (hη : 0 ≤ η) :
    |L.ratio w η| ≤ L.cost η := by
  rw [abs_of_pos (L.ratio_pos w η),ratio,div_le_iff₀
    (Finset.prod_pos fun i _ => Slot.price_pos F η (w i).val),cost,mul_assoc,← Finset.prod_mul_distrib]
  exact (price_stack F hη (L.family w)).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => (Slot.price_pos _ _ _).le)
      (fun i _ => (w i).property.cost hA hu _ hη (L.small i))) (Real.exp_pos _).le)

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support
end
