module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Tuple

/-! The local product against the old graph has the same denominator as the physical tuple of translated words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin

open MeasureTheory Network Network.Flow Critical Finset
open QFTInfra.Foundation (Point Config)
open Reference (Reader)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Recovery.Letter.Restart (wide)
open Scaling.Selection.Letter.Period.Magnetic.Placement (Layout shift)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid Invariant act)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Window (encoded)
open Mark.Tree (nodes nodes_join nodes_scale mem_nodes)
open Slot (Mass Local shrinkBy)
open Placed (Avoid ApartFrom Span Far)
open Precision
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v s : ℝ} {ℓ n : ℕ}
    {V : Finset Site} {L : Layout F u v n} {z w : Flow.Family}
    {θ : Wide} {o : F.Tables}

open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic.Placement (stack translate translate_price)
open Acceleration.Support (Space Fiber Carrier slot toSlot unit tensor send measurable_send)
open Acceleration.Start (relocate measurable_relocate)
open Translation.Reversal
open Translation.Reversal.Monomial (Frozen frozen frozenPrice)
variable {r : ℝ}

open Acceleration.Support (measurable_slot tuple_post)

theorem entry (θ : Wide) (hA : 1 ≤ F.protect) (hs : v < 1/2)
    (L : Layout F v u V.card) (R : Mass F u →L[ℝ] ℝ) (ht : Tested R)
    (Y : ↥V → Space F v r {0}) :
    ∃ f : Table.Map (Tuple F v r V),
      R (L.product θ hA hs (fun i => toSlot r (Y (V.equivFin.symm i)))) =
        N.eval _ (origin Y) f ∧
      ∀ w, charge θ w * f w = R (Slot.point θ (L.assemble (Acceleration.Support.slot ∘ w))) := by
  obtain ⟨t,ht⟩ := ht
  change ∃ f : Table.Map (Tuple F v r V),
    R (L.move θ hA hs (N.tuple (fun i => N.reindex Acceleration.Support.slot measurable_slot
      (Y (V.equivFin.symm i))))) = _ ∧ _
  rw [ht,Layout.move,N.eval_push,tuple_post Acceleration.Support.slot measurable_slot (fun i => Y (V.equivFin.symm i)),
    N.eval_reindex]
  refine ⟨_,rfl,fun w => ?_⟩
  rw [N.pre_apply,N.pull_apply,ht,Slot.point,map_smul,_root_.smul_apply,N.eval_dirac,
    ← mul_assoc]
  exact congrArg (· * _) (mul_div_cancel₀ _ (charge_pos θ w).ne')

theorem place_tuple (θ : Wide) (hA : 1 ≤ F.protect) (hs : v < 1/2)
    (L : Layout F v u V.card) (R : Mass F u →L[ℝ] ℝ) (ht : Tested R)
    (Y : ↥V → Space F v r {0}) (f : Table.Map (Frozen F v r V))
    (hf : ∀ w, frozenPrice θ (send (locate V) w) * f (send (locate V) w) =
      R (Slot.point θ (L.assemble (Acceleration.Support.slot ∘ w)))) :
    N.eval _ (frozen (fun i : ↥V => Acceleration.Start.move F v r i.val (Y i))) f =
      R (L.product θ hA hs (fun i => toSlot r (Y (V.equivFin.symm i)))) := by
  obtain ⟨t,h₁,h₂⟩ := entry θ hA hs L R ht Y
  rw [frozen_tuple,N.eval_reindex,h₁]
  refine congrArg (N.eval _ (origin Y)) (Table.ext fun w => ?_)
  rw [N.pre_apply]
  apply mul_left_cancel₀ (charge_pos θ w).ne'
  rw [h₂,← frozen_charge,hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
