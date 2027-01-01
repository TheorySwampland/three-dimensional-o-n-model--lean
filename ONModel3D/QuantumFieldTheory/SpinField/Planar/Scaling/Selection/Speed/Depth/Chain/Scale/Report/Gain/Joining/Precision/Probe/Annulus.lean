module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Exterior

/-! Legs in the outer annulus can be tested against every valid diagram in the inner cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe

open MeasureTheory Network Network.Flow Finset Critical
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Recovery (Exterior)
open Letter.Period.Magnetic.Initial (Tested)
open Slot (Mass ValidLocal price price_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ}
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (hvu : v ≤ u) (hv : v < 1/2)
    (θ : Wide) (o : F.Tables)

def Clear (F : Frame κ) (v : ℝ) (w : Flow.Family) :=
  ∀ i, v + F.protect * (w.2 i).last F.ratio.val ≤ ‖(w.2 i).center‖

theorem measurable_clear : MeasurableSet {w | Clear F v w} := by
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  change MeasurableSet {x : Fin n → Item |
    ∀ i, v + F.protect * (x i).last F.ratio.val ≤ ‖(x i).center‖}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le
    (measurable_const.add (((Item.measurable_last _).comp (measurable_pi_apply i)).const_mul _))
    (Item.measurable_center.comp (measurable_pi_apply i)).norm

theorem exterior {x : Slot.Local F u} (h : Clear F v x.val) : Exterior F v x.val :=
  ⟨⟨x.property.1,x.property.2.1⟩,fun i => Or.inl (h i)⟩

include hvu hA in
theorem valid {x : Slot.Local F u} (h : Clear F v x.val) (y : Slot.Local F v) :
    ValidLocal F u (join x.val y.val) :=
  Letter.Period.Magnetic.Placement.local_join x.property
    ⟨y.property.1,y.property.2.1,fun i => (y.property.2.2 i).trans_le hvu⟩
    (fun i j => ((exterior h).outside i).free hA (y.property.2.2 j))

include hvu hA hu in
theorem cost {x : Slot.Local F u} (h : Clear F v x.val) (y : Slot.Local F v) :
    |(Slot.price F θ.val x.val * Slot.price F θ.val y.val)⁻¹| *
      load F.ratio.val F.cost θ.val (join x.val y.val) ≤ 1 := by
  have hp := mul_pos (price_pos F θ.val x.val) (price_pos F θ.val y.val)
  rw [abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
  exact ((valid hA hvu h y).load_le hA hu θ.nonneg).trans
    (Slot.price_join F θ.nonneg _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
