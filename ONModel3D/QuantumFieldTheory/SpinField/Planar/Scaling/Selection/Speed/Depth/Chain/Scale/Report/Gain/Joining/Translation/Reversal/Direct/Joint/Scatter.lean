module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Transfer

/-! A singleton is isolated globally exactly when isolated in its chosen child. Move the lift to its fine position before performing the products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint

open Finset Filter Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet Isolated anchor)
open Acceleration.Cluster (Scheme site castMap)
open Shield.Final.Frozen (Row points)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update_self update_of_ne)
open Slot (Mass)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m n : ℕ}
    {X Y : Finset Site} {D S T : Finset (Finset Site)} {i : Site}
    (η : Wide) {f : Row F u r → ℝ}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

open Turn.Draw (Choice choices mem_choices assemble ensemble)
open Shield.Final.Frozen (rows returnAt at_anchor adapt)

variable (g : Scheme F u r H δ m a) (hT : Packet H T) (c : Choice m H S T)

theorem isolated (j : ↥T) (hX : X ∈ (c j).val.1) (geo : Register.Geometry m H r u δ)
    (h : Packet H T) :
    Isolated m H (assemble c) X ↔ Isolated m H (c j).val.1 X := by
  have hh : T ∈ Translation.Packet.packets H T := Translation.Packet.mem_packets.mpr ⟨Subset.rfl,h⟩
  rw [Translation.Packet.packets_eq (fun X hX => h.connected X hX)] at hh
  exact (Turn.Draw.components c ((Translation.Vacuum.blocks _).mem_families.mp hh).2).isolated
    geo (Turn.Draw.mem_ensemble.mpr ⟨j,rfl⟩) hX

theorem return_put (e : X = {i}) (μ : Mass F u) :
    returnAt F u r e (cast (congrArg (Space F u r) e.symm) (place F u r i μ)) = μ := by
  subst X
  exact home_place μ

variable (P : Mass F u →L[ℝ] Mass F u) (x : Row F u r)

theorem adapt_change (hX : X ∈ S) (hi : Isolated m H S X ↔ Isolated m H D X) :
    adapt P r m H D X (x X) = adapt (ContinuousLinearMap.id ℝ _) r m H D X (change m H S P x X) := by
  unfold adapt
  by_cases he : Isolated m H D X
  · rw [dite_eq_left he,dite_eq_left he,change,dite_eq_left ⟨hX,hi.mpr he⟩]
    simp only [Shield.Final.Frozen.cast_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
    exact congrArg (cast _) (congrArg (Support.toSingle r) (return_put (r := r)
      (at_anchor he.1) (P (returnAt F u r (at_anchor he.1) (x X)))).symm)
  rw [change,dite_eq_right (show ¬ (X ∈ S ∧ Isolated m H S X) from fun h => he (hi.mp h.2)),
    dite_eq_right he,dite_eq_right he]

include hT in
theorem rows_change :
    rows g η P c x = rows g η (ContinuousLinearMap.id ℝ _) c (change m H (assemble c) P x) := by
  funext Y
  by_cases hY : Y ∈ T
  · let j : ↥T := ⟨Y,hY⟩
    rw [rows,dite_eq_left hY,rows,dite_eq_left hY]
    unfold Shield.Final.Frozen.contribution Shield.Final.Frozen.product
    refine congrArg (cast _) (congrArg _ (congrArg _ (funext fun i => ?_)))
    have hi := ((mem_choices.mp (c j).property).2.1.1.enumerate i).property
    exact adapt_change P x (Turn.Draw.mem_assemble.mpr ⟨j,hi⟩) (isolated c j hi g.geometry hT)
  rw [rows,dite_eq_right hY,rows,dite_eq_right hY]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint
end
